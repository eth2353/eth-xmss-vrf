//! Best-effort per-user cache. Only built-in kernel and batch choices are accepted.

use std::env;
use std::fs::{self, File};
use std::hash::{DefaultHasher, Hash, Hasher};
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};

use super::{KERNELS, Kernel, batches};
use crate::gpu::{XMSS_FOLD_WGSL, XMSS_STREAMED_WGSL, XMSS_WGSL};

fn directory() -> Option<PathBuf> {
    let dir = |name| env::var_os(name).map(PathBuf::from).filter(|p| p.is_absolute());
    if let Some(path) = env::var_os("ETH_XMSS_VRF_GPU_CACHE_DIR") {
        let path = PathBuf::from(path);
        return path.is_absolute().then_some(path);
    }
    let base = if cfg!(windows) {
        dir("LOCALAPPDATA")?
    } else if cfg!(target_os = "macos") {
        dir("HOME")?.join("Library/Caches")
    } else {
        dir("XDG_CACHE_HOME").or_else(|| dir("HOME").map(|p| p.join(".cache")))?
    };
    Some(base.join("eth-xmss-vrf"))
}

pub(super) fn path(info: &wgpu::AdapterInfo) -> Option<PathBuf> {
    Some(directory()?.join(format!("xmss-{:016x}.txt", fingerprint(info))))
}

pub(super) fn fingerprint(info: &wgpu::AdapterInfo) -> u64 {
    // Includes backend, driver, PCI identity where available, and shader sources.
    // Bump the schema for policy changes. Hash changes across Rust versions only cause a miss.
    let mut hash = DefaultHasher::new();
    (
        "xmss-v1",
        env!("CARGO_PKG_VERSION"),
        env::consts::OS,
        env::consts::ARCH,
        info,
        XMSS_WGSL,
        XMSS_FOLD_WGSL,
        XMSS_STREAMED_WGSL,
    )
        .hash(&mut hash);
    hash.finish()
}

fn record(kernel: Kernel, batch: u32) -> String {
    match kernel {
        Kernel::Portable => format!("portable {batch}\n"),
        Kernel::Streamed(width) => format!("streamed {width} {batch}\n"),
    }
}

pub(super) fn load(path: &Path, limit: u32) -> Option<(Kernel, u32)> {
    if !path.symlink_metadata().ok()?.is_file() {
        return None;
    }
    let mut data = String::new();
    File::open(path).ok()?.take(64).read_to_string(&mut data).ok()?;
    parse(&data, limit)
}

fn parse(data: &str, limit: u32) -> Option<(Kernel, u32)> {
    for kernel in KERNELS {
        for &batch in batches(limit) {
            if data == record(kernel, batch) {
                return Some((kernel, batch));
            }
        }
    }
    None
}

pub(super) fn store(path: &Path, kernel: Kernel, batch: u32) -> io::Result<()> {
    if let Some(dir) = path.parent() {
        fs::create_dir_all(dir)?;
    }
    // A racing process sees either a complete record or a cache miss.
    let tmp = path.with_extension(format!("{}.tmp", std::process::id()));
    let mut file = File::create_new(&tmp)?;
    let result = file.write_all(record(kernel, batch).as_bytes());
    drop(file);
    let result = result.and_then(|()| fs::rename(&tmp, path));
    if result.is_err() {
        let _ = fs::remove_file(tmp);
    }
    result
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gpu::{MAX_XMSS_BATCH_NODES_CONSERVATIVE, MAX_XMSS_BATCH_NODES_DISCRETE};

    #[test]
    fn only_supported_records_can_be_loaded() {
        let small = MAX_XMSS_BATCH_NODES_CONSERVATIVE;
        let large = MAX_XMSS_BATCH_NODES_DISCRETE;
        for limit in [small, large] {
            for kernel in KERNELS {
                for &batch in batches(limit) {
                    assert!(batch != 0 && batch <= limit);
                    assert_eq!(parse(&record(kernel, batch), limit), Some((kernel, batch)));
                }
            }
        }
        assert_eq!(parse(&record(Kernel::Portable, large), small), None);
        for bad in [
            "",
            "streamed 32 256\n",
            "portable 0\n",
            "portable 256",
            "portable 256\nmore",
            "portable 4294967295\n",
        ] {
            assert_eq!(parse(bad, large), None);
        }
    }

    #[test]
    fn incomplete_or_unwritable_cache_is_optional() {
        let root = env::temp_dir().join(format!("eth-xmss-vrf-test-{:016x}", rand::random::<u64>()));
        fs::create_dir(&root).unwrap();
        let path = root.join("test.txt");
        let limit = MAX_XMSS_BATCH_NODES_DISCRETE;
        assert_eq!(load(&path, limit), None);
        fs::write(&path, [0xff; 1024]).unwrap();
        assert_eq!(load(&path, limit), None);
        store(&path, Kernel::Streamed(128), 256).unwrap();
        assert_eq!(load(&path, limit), Some((Kernel::Streamed(128), 256)));
        assert!(store(&path.join("child"), Kernel::Portable, limit).is_err());
        assert_eq!(load(&path, limit), Some((Kernel::Streamed(128), 256)));
        fs::remove_file(path).unwrap();
        fs::remove_dir(root).unwrap();
    }
}
