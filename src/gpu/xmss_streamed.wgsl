// Stream one WOTS+C leaf per thread, then fold 256 level-2 roots per cached node.
// The host specializes only the first pass. All widths divide 1,024 leaves exactly.
override LEAVES: u32 = 256u;

var<workgroup> shared_nodes: array<array<vec2<u32>, 3>, 256>;

// The WOTS+C chain step always hashes one Keccak block and takes 20 output bytes.
fn keccak_chain_digest(
    in3: vec2<u32>, in4: vec2<u32>, s5_step: vec2<u32>, val: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    // In round 0 only lanes 0..7 and the padding bit in lane 16 are nonzero inputs.
    let in5 = s5_step | (val[0] << vec2<u32>(8u));
    let in6 = (val[0] >> vec2<u32>(24u)) | (val[1] << vec2<u32>(8u));
    let in7 = (val[1] >> vec2<u32>(24u)) | (val[2] << vec2<u32>(8u)) | vec2<u32>(0x01000000u, 0u);
    let pad80 = vec2<u32>(0u, 0x80000000u);
    let c0_0 = pp_il0 ^ in5;
    let c1_0 = pp_il1 ^ in6 ^ pad80;
    let c2_0 = pp_il2 ^ in7;
    let c3_0 = in3;
    let c4_0 = in4;

    let d0_0 = c4_0 ^ rol1(c1_0);
    let d1_0 = c0_0 ^ rol1(c2_0);
    let d2_0 = c1_0 ^ rol1(c3_0);
    let d3_0 = c2_0 ^ rol1(c4_0);
    let d4_0 = c3_0 ^ rol1(c0_0);

    var a0  = pp_il0 ^ d0_0;
    var a10 = rol1(pp_il1 ^ d1_0);
    var a20 = rol_even(pp_il2 ^ d2_0, 31u);
    var a5  = rol_even(in3 ^ d3_0, 14u);
    var a15 = rol_odd(in4 ^ d4_0, 13u);

    var a16 = rol_even(in5 ^ d0_0, 18u);
    var a1  = rol_even(in6 ^ d1_0, 22u);
    var a11 = rol_even(in7 ^ d2_0, 3u);
    var a21 = rol_odd(d3_0, 27u);
    var a6  = rol_even(d4_0, 10u);

    var a7  = rol_odd(d0_0, 1u);
    var a17 = rol_even(d1_0, 5u);
    var a2  = rol_odd(d2_0, 21u);
    var a12 = rol_odd(d3_0, 12u);
    var a22 = rol_odd(d4_0, 19u);

    var a23 = rol_odd(d0_0, 20u);
    var a8  = rol_odd(pad80 ^ d1_0, 22u);
    var a18 = rol_odd(d2_0, 7u);
    var a3  = rol_odd(d3_0, 10u);
    var a13 = rol_even(d4_0, 4u);

    var a14 = rol_even(d0_0, 9u);
    var a24 = rol_even(d1_0, 1u);
    var a9  = rol_odd(d2_0, 30u);
    var a19 = rol_even(d3_0, 28u);
    var a4  = rol_even(d4_0, 7u);

    {
        var r0 = a0; var r1 = a1;
        a0 ^= ((~a1) & a2) ^ vec2<u32>(1u, 0u);
        a1 ^= (~a2) & a3; a2 ^= (~a3) & a4; a3 ^= (~a4) & r0; a4 ^= (~r0) & r1;

        r0 = a5; r1 = a6;
        a5 ^= (~a6) & a7; a6 ^= (~a7) & a8; a7 ^= (~a8) & a9; a8 ^= (~a9) & r0; a9 ^= (~r0) & r1;

        r0 = a10; r1 = a11;
        a10 ^= (~a11) & a12; a11 ^= (~a12) & a13; a12 ^= (~a13) & a14; a13 ^= (~a14) & r0; a14 ^= (~r0) & r1;

        r0 = a15; r1 = a16;
        a15 ^= (~a16) & a17; a16 ^= (~a17) & a18; a17 ^= (~a18) & a19; a18 ^= (~a19) & r0; a19 ^= (~r0) & r1;

        r0 = a20; r1 = a21;
        a20 ^= (~a21) & a22; a21 ^= (~a22) & a23; a22 ^= (~a23) & a24; a23 ^= (~a24) & r0; a24 ^= (~r0) & r1;
    }

    // Carry Theta parities so their XORs can overlap Chi. One round per loop reduces register use.
    var c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
    var c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
    var c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
    var c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
    var c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    for (var round: u32 = 1u; round < 23u; round++) {
        var d = c4 ^ rol1(c1); a0 ^= d; a5 ^= d; a10 ^= d; a15 ^= d; a20 ^= d;
        d = c0 ^ rol1(c2);     a1 ^= d; a6 ^= d; a11 ^= d; a16 ^= d; a21 ^= d;
        d = c1 ^ rol1(c3);     a2 ^= d; a7 ^= d; a12 ^= d; a17 ^= d; a22 ^= d;
        d = c2 ^ rol1(c4);     a3 ^= d; a8 ^= d; a13 ^= d; a18 ^= d; a23 ^= d;
        d = c3 ^ rol1(c0);     a4 ^= d; a9 ^= d; a14 ^= d; a19 ^= d; a24 ^= d;

        let t_pi = rol1(a1);
        a1  = rol_even(a6, 22u);  a6  = rol_even(a9, 10u);  a9  = rol_odd(a22, 30u); a22 = rol_odd(a14, 19u);
        a14 = rol_even(a20, 9u);  a20 = rol_even(a2, 31u);  a2  = rol_odd(a12, 21u); a12 = rol_odd(a13, 12u);
        a13 = rol_even(a19, 4u);  a19 = rol_even(a23, 28u); a23 = rol_odd(a15, 20u); a15 = rol_odd(a4, 13u);
        a4  = rol_even(a24, 7u);  a24 = rol_even(a21, 1u);  a21 = rol_odd(a8, 27u);  a8  = rol_odd(a16, 22u);
        a16 = rol_even(a5, 18u);  a5  = rol_even(a3, 14u);  a3  = rol_odd(a18, 10u); a18 = rol_odd(a17, 7u);
        a17 = rol_even(a11, 5u);  a11 = rol_even(a7, 3u);   a7  = rol_odd(a10, 1u);  a10 = t_pi;

        var r0 = a0; var r1 = a1;
        a0 = (a0 ^ vec2<u32>(RC_EVEN[round], RC_ODD[round])) ^ ((~a1) & a2);
        a1 ^= (~a2) & a3; a2 ^= (~a3) & a4; a3 ^= (~a4) & r0; a4 ^= (~r0) & r1;
        r0 = a5; r1 = a6;
        a5 ^= (~a6) & a7; a6 ^= (~a7) & a8; a7 ^= (~a8) & a9; a8 ^= (~a9) & r0; a9 ^= (~r0) & r1;
        r0 = a10; r1 = a11;
        a10 ^= (~a11) & a12; a11 ^= (~a12) & a13; a12 ^= (~a13) & a14; a13 ^= (~a14) & r0; a14 ^= (~r0) & r1;
        r0 = a15; r1 = a16;
        a15 ^= (~a16) & a17; a16 ^= (~a17) & a18; a17 ^= (~a18) & a19; a18 ^= (~a19) & r0; a19 ^= (~r0) & r1;
        r0 = a20; r1 = a21;
        a20 ^= (~a21) & a22; a21 ^= (~a22) & a23; a22 ^= (~a23) & a24; a23 ^= (~a24) & r0; a24 ^= (~r0) & r1;

        c0 = a0 ^ a5 ^ a10 ^ a15 ^ a20;
        c1 = a1 ^ a6 ^ a11 ^ a16 ^ a21;
        c2 = a2 ^ a7 ^ a12 ^ a17 ^ a22;
        c3 = a3 ^ a8 ^ a13 ^ a18 ^ a23;
        c4 = a4 ^ a9 ^ a14 ^ a19 ^ a24;
    }

    // Only the first 20 bytes leave round 23.
    let b0_f = a0 ^ (c4 ^ rol1(c1));
    let b1_f = rol_even(a6 ^ (c0 ^ rol1(c2)), 22u);
    let b2_f = rol_odd(a12 ^ (c1 ^ rol1(c3)), 21u);
    let b3_f = rol_odd(a18 ^ (c2 ^ rol1(c4)), 10u);
    let b4_f = rol_even(a24 ^ (c3 ^ rol1(c0)), 7u);

    return array<vec2<u32>, 3>(
        b0_f ^ ((~b1_f) & b2_f) ^ vec2<u32>(0u, 0x80008082u),
        b1_f ^ ((~b2_f) & b3_f),
        (b2_f ^ ((~b3_f) & b4_f)) & vec2<u32>(0x0000ffffu),
    );
}

// Consume one of the 17 lanes of a Keccak rate block. A zero input squeezes
// the old lane. Constant indices avoid spilling the two states to local memory.
fn rate_lane(s: ptr<function, array<vec2<u32>, 25>>, pos: ptr<function, u32>, v: vec2<u32>) -> vec2<u32> {
    var out: vec2<u32>;
    switch *pos {
        case 0u: { out = (*s)[0]; (*s)[0] ^= v; }
        case 1u: { out = (*s)[1]; (*s)[1] ^= v; }
        case 2u: { out = (*s)[2]; (*s)[2] ^= v; }
        case 3u: { out = (*s)[3]; (*s)[3] ^= v; }
        case 4u: { out = (*s)[4]; (*s)[4] ^= v; }
        case 5u: { out = (*s)[5]; (*s)[5] ^= v; }
        case 6u: { out = (*s)[6]; (*s)[6] ^= v; }
        case 7u: { out = (*s)[7]; (*s)[7] ^= v; }
        case 8u: { out = (*s)[8]; (*s)[8] ^= v; }
        case 9u: { out = (*s)[9]; (*s)[9] ^= v; }
        case 10u: { out = (*s)[10]; (*s)[10] ^= v; }
        case 11u: { out = (*s)[11]; (*s)[11] ^= v; }
        case 12u: { out = (*s)[12]; (*s)[12] ^= v; }
        case 13u: { out = (*s)[13]; (*s)[13] ^= v; }
        case 14u: { out = (*s)[14]; (*s)[14] ^= v; }
        case 15u: { out = (*s)[15]; (*s)[15] ^= v; }
        default: { out = (*s)[16]; (*s)[16] ^= v; }
    }
    *pos += 1u;
    if (*pos == 17u) {
        keccak_f1600(s);
        *pos = 0u;
    }
    return out;
}

fn advance_chain(
    s3_chain: vec2<u32>, s4_kp: vec2<u32>, i: u32, start: array<vec2<u32>, 3>,
) -> array<vec2<u32>, 3> {
    let s4_chain = s4_kp | to_interleaved_hi(i << 8u);
    var val = start;
    for (var step = 0u; step < 3u; step++) {
        // Split the two step bits across the even and odd halves of the address.
        let s5_step = vec2<u32>((step & 1u) << 4u, (step & 2u) << 3u);
        val = keccak_chain_digest(s3_chain, s4_chain, s5_step, val);
    }
    return val;
}

fn wots_leaf(e: u32) -> array<vec2<u32>, 3> {
    let s3_chain = to_interleaved_hi(bswap32(e) << 16u);
    var prf = init_prefix(5u, e, 0u, 0u);
    prf[5] = to_interleaved(params.seed0 << 16u, (params.seed0 >> 16u) | (params.seed1 << 16u));
    prf[6] = to_interleaved((params.seed1 >> 16u) | (params.seed2 << 16u), (params.seed2 >> 16u) | (params.seed3 << 16u));
    prf[7] = to_interleaved((params.seed3 >> 16u) | (params.seed4 << 16u), (params.seed4 >> 16u) | (params.seed5 << 16u));
    prf[8] = to_interleaved((params.seed5 >> 16u) | (params.seed6 << 16u), (params.seed6 >> 16u) | (params.seed7 << 16u));
    prf[9] = to_interleaved((params.seed7 >> 16u) | 0x001f0000u, 0u);
    prf[16] = vec2<u32>(0u, 0x80000000u);
    keccak_f1600(&prf);

    var pk = init_prefix(1u, e, 0u, 0u);
    let s4_kp = pk[4];
    var prf_pos = 0u;

    // The 42-byte prefix fills five lanes and the first two bytes of the sixth.
    var pk_pos = 5u;
    var carry = vec2<u32>(0u);
    var next_half = vec2<u32>(0u);
    let half = vec2<u32>(16u);
    let two_bytes = vec2<u32>(8u);
    let six_bytes = vec2<u32>(24u);
    let mask = vec2<u32>(0xffffu);

    for (var i = 0u; i < 80u; i++) {
        let a = rate_lane(&prf, &prf_pos, vec2<u32>(0u));
        let b = rate_lane(&prf, &prf_pos, vec2<u32>(0u));

        // Save the upper half of the third lane for the odd chain.
        var input: array<vec2<u32>, 3>;
        if ((i & 1u) == 0u) {
            let c = rate_lane(&prf, &prf_pos, vec2<u32>(0u));
            input = array<vec2<u32>, 3>(a, b, c & mask);
            next_half = c >> half;
        } else {
            input = array<vec2<u32>, 3>(next_half | (a << half), (a >> half) | (b << half), b >> half);
        }

        let v = advance_chain(s3_chain, s4_kp, i, input);

        // Two prefix bytes precede the chain values. Carry six bytes after
        // the even chain and two after the odd one (four bits per u32 per byte).
        if ((i & 1u) == 0u) {
            rate_lane(&pk, &pk_pos, carry | (v[0] << two_bytes));
            rate_lane(&pk, &pk_pos, (v[0] >> six_bytes) | (v[1] << two_bytes));
            carry = (v[1] >> six_bytes) | (v[2] << two_bytes);
        } else {
            rate_lane(&pk, &pk_pos, carry | (v[0] << six_bytes));
            rate_lane(&pk, &pk_pos, (v[0] >> two_bytes) | (v[1] << six_bytes));
            rate_lane(&pk, &pk_pos, (v[1] >> two_bytes) | (v[2] << six_bytes));
            carry = v[2] >> two_bytes;
        }
    }

    // (42 + 80 * 20) mod 136 = 10. The final two bytes and delimiter go in lane 1.
    pk[1] ^= carry | vec2<u32>(0x00000100u, 0u);
    pk[16].y ^= 0x80000000u;
    keccak_f1600(&pk);
    return digest_from_state(&pk);
}

fn init_pp() {
    pp_il0 = to_interleaved(params.pp0, params.pp1);
    pp_il1 = to_interleaved(params.pp2, params.pp3);
    pp_il2 = to_interleaved_lo(params.pp4);
}

// Each parent overwrites its left child. The final writer also exports that root.
fn reduce(tid: u32, first: u32, width: u32, low: u32, high: u32) {
    for (var step = 1u; step <= high - low; step++) {
        workgroupBarrier();
        let level = low + step;
        if (tid < (width >> step)) {
            let left = tid << step;
            let right = left + (1u << (step - 1u));
            let idx = (first >> level) + tid;
            shared_nodes[left] = tree_node(level, idx, shared_nodes[left], shared_nodes[right]);
        }
    }
}

@compute @workgroup_size(LEAVES)
fn main(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {
    if (wg.x >= (params.node_count * (1024u / LEAVES))) { return; }
    init_pp();
    let first = (params.base_node << 10u) + (wg.x * LEAVES);
    shared_nodes[tid] = wots_leaf(first + tid);
    reduce(tid, first, LEAVES, 0u, 2u);

    let roots = LEAVES / 4u;
    if (tid < roots) {
        let root = shared_nodes[tid << 2u];
        let base = (wg.x * roots + tid) * 6u;
        for (var i = 0u; i < 3u; i++) {
            out_nodes[base + 2u * i] = root[i].x;
            out_nodes[base + 2u * i + 1u] = root[i].y;
        }
    }
}

// The first pass always supplies 256 roots for one level-10 node.
@group(1) @binding(0) var<storage, read> level2_nodes: array<array<vec2<u32>, 3>>;

@compute @workgroup_size(256)
fn fold(@builtin(workgroup_id) wg: vec3<u32>, @builtin(local_invocation_index) tid: u32) {
    if (wg.x >= params.node_count) { return; }
    init_pp();
    let first = (params.base_node + wg.x) << 10u;
    shared_nodes[tid] = level2_nodes[wg.x * 256u + tid];
    reduce(tid, first, 256u, 2u, 10u);

    if (tid == 0u) {
        let root = shared_nodes[0];
        let w0 = from_interleaved(root[0]);
        let w1 = from_interleaved(root[1]);
        let w2 = from_interleaved(root[2]);
        let out_base = wg.x * 5u;
        out_nodes[out_base]      = w0.x;
        out_nodes[out_base + 1u] = w0.y;
        out_nodes[out_base + 2u] = w1.x;
        out_nodes[out_base + 3u] = w1.y;
        out_nodes[out_base + 4u] = w2.x;
    }
}
