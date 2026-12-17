#define TYPECONFGUARD_BUILDING_DLL
#include "typeconfguard_core.h"

#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
#include <limits>
#include <vector>

#if defined(_MSC_VER)
#  include <immintrin.h>
#  include <intrin.h>
#elif defined(__x86_64__) || defined(_M_X64)
#  include <immintrin.h>
#endif

namespace {

inline bool scalar_boundary_check(uint64_t exp_tag, uint64_t act_tag, uint64_t flags) noexcept {
    if (act_tag != exp_tag) {
        return false;
    }
    const uint64_t sink_conf = (flags >> 0) & 1ULL;
    const uint64_t sink_taint = (flags >> 1) & 1ULL;
    const uint64_t forbid_re = (flags >> 2) & 1ULL;
    const uint64_t locked = (flags >> 3) & 1ULL;
    const uint64_t pay_conf = (flags >> 4) & 1ULL;
    const uint64_t pay_taint = (flags >> 5) & 1ULL;
    const uint64_t is_re = (flags >> 6) & 1ULL;

    if (pay_conf > sink_conf) {
        return false;
    }
    if (pay_taint > sink_taint) {
        return false;
    }
    if ((forbid_re & locked & is_re) != 0ULL) {
        return false;
    }
    return true;
}

inline bool scalar_cap_le(uint64_t m, uint64_t c, uint64_t bm, uint64_t bc) noexcept {
    return ((m & ~bm) == 0ULL) && (c <= bc);
}

struct LockState {
    uint32_t kind;
    uint64_t lo;
    uint64_t hi;
};

inline bool lock_seq(LockState a, LockState b, LockState* out) noexcept {
    if (a.kind != TCG_LOCK_EMPTY && a.kind != TCG_LOCK_SPAN) {
        return false;
    }
    if (b.kind != TCG_LOCK_EMPTY && b.kind != TCG_LOCK_SPAN) {
        return false;
    }
    if (a.kind == TCG_LOCK_EMPTY && b.kind == TCG_LOCK_EMPTY) {
        out->kind = TCG_LOCK_EMPTY;
        out->lo = 0;
        out->hi = 0;
        return true;
    }
    if (a.kind == TCG_LOCK_EMPTY && b.kind == TCG_LOCK_SPAN) {
        if (b.lo > b.hi) {
            return false;
        }
        *out = b;
        return true;
    }
    if (a.kind == TCG_LOCK_SPAN && b.kind == TCG_LOCK_EMPTY) {
        if (a.lo > a.hi) {
            return false;
        }
        *out = a;
        return true;
    }
    /* Both spans: lo1 <= hi1 && lo2 <= hi2 && hi1 < lo2 */
    if (a.lo > a.hi || b.lo > b.hi || !(a.hi < b.lo)) {
        return false;
    }
    out->kind = TCG_LOCK_SPAN;
    out->lo = a.lo;
    out->hi = b.hi;
    return true;
}

inline uint32_t rotr32(uint32_t x, uint32_t n) noexcept {
    return (x >> n) | (x << (32u - n));
}

inline uint32_t read_be32(const uint8_t* p) noexcept {
    return (static_cast<uint32_t>(p[0]) << 24) |
           (static_cast<uint32_t>(p[1]) << 16) |
           (static_cast<uint32_t>(p[2]) << 8) |
           static_cast<uint32_t>(p[3]);
}

constexpr uint32_t kSha256K[64] = {
    0x428a2f98u, 0x71374491u, 0xb5c0fbcfu, 0xe9b5dba5u,
    0x3956c25bu, 0x59f111f1u, 0x923f82a4u, 0xab1c5ed5u,
    0xd807aa98u, 0x12835b01u, 0x243185beu, 0x550c7dc3u,
    0x72be5d74u, 0x80deb1feu, 0x9bdc06a7u, 0xc19bf174u,
    0xe49b69c1u, 0xefbe4786u, 0x0fc19dc6u, 0x240ca1ccu,
    0x2de92c6fu, 0x4a7484aau, 0x5cb0a9dcu, 0x76f988dau,
    0x983e5152u, 0xa831c66du, 0xb00327c8u, 0xbf597fc7u,
    0xc6e00bf3u, 0xd5a79147u, 0x06ca6351u, 0x14292967u,
    0x27b70a85u, 0x2e1b2138u, 0x4d2c6dfcu, 0x53380d13u,
    0x650a7354u, 0x766a0abbu, 0x81c2c92eu, 0x92722c85u,
    0xa2bfe8a1u, 0xa81a664bu, 0xc24b8b70u, 0xc76c51a3u,
    0xd192e819u, 0xd6990624u, 0xf40e3585u, 0x106aa070u,
    0x19a4c116u, 0x1e376c08u, 0x2748774cu, 0x34b0bcb5u,
    0x391c0cb3u, 0x4ed8aa4au, 0x5b9cca4fu, 0x682e6ff3u,
    0x748f82eeu, 0x78a5636fu, 0x84c87814u, 0x8cc70208u,
    0x90befffau, 0xa4506cebu, 0xbef9a3f7u, 0xc67178f2u
};

inline void sha256_compress(uint32_t state[8], const uint8_t block[64]) noexcept {
    uint32_t w[64];
    for (int i = 0; i < 16; ++i) {
        w[i] = read_be32(block + i * 4);
    }
    for (int i = 16; i < 64; ++i) {
        const uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
        const uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
        w[i] = w[i - 16] + s0 + w[i - 7] + s1;
    }

    uint32_t a = state[0];
    uint32_t b = state[1];
    uint32_t c = state[2];
    uint32_t d = state[3];
    uint32_t e = state[4];
    uint32_t f = state[5];
    uint32_t g = state[6];
    uint32_t h = state[7];

    for (int i = 0; i < 64; ++i) {
        const uint32_t big_s1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
        const uint32_t ch = (e & f) ^ ((~e) & g);
        const uint32_t temp1 = h + big_s1 + ch + kSha256K[i] + w[i];
        const uint32_t big_s0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
        const uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
        const uint32_t temp2 = big_s0 + maj;

        h = g;
        g = f;
        f = e;
        e = d + temp1;
        d = c;
        c = b;
        b = a;
        a = temp1 + temp2;
    }

    state[0] += a;
    state[1] += b;
    state[2] += c;
    state[3] += d;
    state[4] += e;
    state[5] += f;
    state[6] += g;
    state[7] += h;
}

}  // namespace

extern "C" {

TCG_API int32_t tcg_cpu_has_avx512f(void) {
#if defined(__AVX512F__)
#  if defined(_MSC_VER)
    int cpu_info[4] = {0, 0, 0, 0};
    __cpuid(cpu_info, 1);
    const bool osxsave = (cpu_info[2] & (1 << 27)) != 0;
    if (!osxsave) {
        return 0;
    }
    const unsigned long long xcr0 = _xgetbv(0);
    if ((xcr0 & 0xE6ULL) != 0xE6ULL) {
        return 0;
    }
    __cpuidex(cpu_info, 7, 0);
    return (cpu_info[1] & (1 << 16)) != 0 ? 1 : 0;
#  else
    return 1;
#  endif
#else
    return 0;
#endif
}

TCG_API size_t tcg_check_boundary_batch_avx512(
    const uint64_t* expected_tags,
    const uint64_t* actual_tags,
    const uint64_t* packed_flags,
    uint8_t* out_ok,
    size_t count) {
    if (count == 0) {
        return 0;
    }
    if (!expected_tags || !actual_tags || !packed_flags || !out_ok) {
        return 0;
    }

    size_t admitted = 0;

#if defined(__AVX512F__)
    const __m512i v_zero = _mm512_setzero_si512();
    const __m512i v_one = _mm512_set1_epi64(1);

    size_t i = 0;
    for (; i < count; i += 8) {
        const size_t rem = count - i;
        const size_t lanes = rem < 8 ? rem : 8;
        const __mmask8 lane_mask =
            (lanes == 8) ? static_cast<__mmask8>(0xFFu)
                         : static_cast<__mmask8>((1u << lanes) - 1u);

        const __m512i v_exp = _mm512_maskz_loadu_epi64(lane_mask, expected_tags + i);
        const __m512i v_act = _mm512_maskz_loadu_epi64(lane_mask, actual_tags + i);
        const __m512i v_flg = _mm512_maskz_loadu_epi64(lane_mask, packed_flags + i);

        /* 1. Exact runtime tag match */
        const __mmask8 m_tag = _mm512_cmpeq_epi64_mask(v_act, v_exp);

        /* 2. IFC confidentiality flow: !(pay_conf=1 && sink_conf=0) */
        const __m512i v_sink_conf = _mm512_and_si512(v_flg, v_one);
        const __m512i v_pay_conf = _mm512_and_si512(_mm512_srli_epi64(v_flg, 4), v_one);
        const __m512i v_conf_bad = _mm512_andnot_si512(v_sink_conf, v_pay_conf);
        const __mmask8 m_conf = _mm512_cmpeq_epi64_mask(v_conf_bad, v_zero);

        /* 3. IFC taint integrity flow: !(pay_taint=1 && sink_taint=0) */
        const __m512i v_sink_taint = _mm512_and_si512(_mm512_srli_epi64(v_flg, 1), v_one);
        const __m512i v_pay_taint = _mm512_and_si512(_mm512_srli_epi64(v_flg, 5), v_one);
        const __m512i v_taint_bad = _mm512_andnot_si512(v_sink_taint, v_pay_taint);
        const __mmask8 m_taint = _mm512_cmpeq_epi64_mask(v_taint_bad, v_zero);

        /* 4. Reentrancy guard: !(forbid_re && locked && is_reentrant) */
        const __m512i v_forbid = _mm512_and_si512(_mm512_srli_epi64(v_flg, 2), v_one);
        const __m512i v_locked = _mm512_and_si512(_mm512_srli_epi64(v_flg, 3), v_one);
        const __m512i v_is_re = _mm512_and_si512(_mm512_srli_epi64(v_flg, 6), v_one);
        const __m512i v_re_bad = _mm512_and_si512(_mm512_and_si512(v_forbid, v_locked), v_is_re);
        const __mmask8 m_re = _mm512_cmpeq_epi64_mask(v_re_bad, v_zero);

        const uint32_t ok_bits = static_cast<uint32_t>(m_tag & m_conf & m_taint & m_re & lane_mask);
        for (size_t k = 0; k < lanes; ++k) {
            const uint8_t ok = static_cast<uint8_t>((ok_bits >> k) & 1u);
            out_ok[i + k] = ok;
            admitted += ok;
        }
    }
#else
    for (size_t i = 0; i < count; ++i) {
        const uint8_t ok = scalar_boundary_check(expected_tags[i], actual_tags[i], packed_flags[i]) ? 1u : 0u;
        out_ok[i] = ok;
        admitted += ok;
    }
#endif
    return admitted;
}

TCG_API size_t tcg_verify_cap_pom_batch_avx512(
    const uint64_t* req_masks,
    const uint64_t* req_costs,
    const uint64_t* budget_masks,
    const uint64_t* budget_costs,
    uint8_t* out_ok,
    size_t count) {
    if (count == 0) {
        return 0;
    }
    if (!req_masks || !req_costs || !budget_masks || !budget_costs || !out_ok) {
        return 0;
    }

    size_t passed = 0;

#if defined(__AVX512F__)
    const __m512i v_zero = _mm512_setzero_si512();
    for (size_t i = 0; i < count; i += 8) {
        const size_t rem = count - i;
        const size_t lanes = rem < 8 ? rem : 8;
        const __mmask8 lane_mask =
            (lanes == 8) ? static_cast<__mmask8>(0xFFu)
                         : static_cast<__mmask8>((1u << lanes) - 1u);

        const __m512i v_rm = _mm512_maskz_loadu_epi64(lane_mask, req_masks + i);
        const __m512i v_rc = _mm512_maskz_loadu_epi64(lane_mask, req_costs + i);
        const __m512i v_bm = _mm512_maskz_loadu_epi64(lane_mask, budget_masks + i);
        const __m512i v_bc = _mm512_maskz_loadu_epi64(lane_mask, budget_costs + i);

        /* (req_mask & ~budget_mask) == 0 */
        const __m512i v_excess = _mm512_andnot_si512(v_bm, v_rm);
        const __mmask8 m_mask = _mm512_cmpeq_epi64_mask(v_excess, v_zero);
        const __mmask8 m_cost = _mm512_cmple_epu64_mask(v_rc, v_bc);

        const uint32_t ok_bits = static_cast<uint32_t>(m_mask & m_cost & lane_mask);
        for (size_t k = 0; k < lanes; ++k) {
            const uint8_t ok = static_cast<uint8_t>((ok_bits >> k) & 1u);
            out_ok[i + k] = ok;
            passed += ok;
        }
    }
#else
    for (size_t i = 0; i < count; ++i) {
        const uint8_t ok = scalar_cap_le(req_masks[i], req_costs[i], budget_masks[i], budget_costs[i]) ? 1u : 0u;
        out_ok[i] = ok;
        passed += ok;
    }
#endif
    return passed;
}

TCG_API size_t tcg_verify_cap_mul_batch_avx512(
    const uint64_t* m1,
    const uint64_t* c1,
    const uint64_t* m2,
    const uint64_t* c2,
    const uint64_t* budget_masks,
    const uint64_t* budget_costs,
    uint8_t* out_ok,
    size_t count) {
    if (count == 0) {
        return 0;
    }
    if (!m1 || !c1 || !m2 || !c2 || !budget_masks || !budget_costs || !out_ok) {
        return 0;
    }

    size_t passed = 0;

#if defined(__AVX512F__)
    const __m512i v_zero = _mm512_setzero_si512();
    for (size_t i = 0; i < count; i += 8) {
        const size_t rem = count - i;
        const size_t lanes = rem < 8 ? rem : 8;
        const __mmask8 lane_mask =
            (lanes == 8) ? static_cast<__mmask8>(0xFFu)
                         : static_cast<__mmask8>((1u << lanes) - 1u);

        const __m512i vm1 = _mm512_maskz_loadu_epi64(lane_mask, m1 + i);
        const __m512i vc1 = _mm512_maskz_loadu_epi64(lane_mask, c1 + i);
        const __m512i vm2 = _mm512_maskz_loadu_epi64(lane_mask, m2 + i);
        const __m512i vc2 = _mm512_maskz_loadu_epi64(lane_mask, c2 + i);
        const __m512i vbm = _mm512_maskz_loadu_epi64(lane_mask, budget_masks + i);
        const __m512i vbc = _mm512_maskz_loadu_epi64(lane_mask, budget_costs + i);

        const __m512i v_mask = _mm512_or_si512(vm1, vm2);
        const __m512i v_cost = _mm512_add_epi64(vc1, vc2);
        const __mmask8 m_no_ovf = _mm512_cmpge_epu64_mask(v_cost, vc1);
        const __m512i v_excess = _mm512_andnot_si512(vbm, v_mask);
        const __mmask8 m_mask = _mm512_cmpeq_epi64_mask(v_excess, v_zero);
        const __mmask8 m_cost = _mm512_cmple_epu64_mask(v_cost, vbc);

        const uint32_t ok_bits = static_cast<uint32_t>(m_no_ovf & m_mask & m_cost & lane_mask);
        for (size_t k = 0; k < lanes; ++k) {
            const uint8_t ok = static_cast<uint8_t>((ok_bits >> k) & 1u);
            out_ok[i + k] = ok;
            passed += ok;
        }
    }
#else
    for (size_t i = 0; i < count; ++i) {
        const uint64_t cm = m1[i] | m2[i];
        const uint64_t cc = c1[i] + c2[i];
        const bool no_ovf = cc >= c1[i];
        const uint8_t ok = (no_ovf && scalar_cap_le(cm, cc, budget_masks[i], budget_costs[i])) ? 1u : 0u;
        out_ok[i] = ok;
        passed += ok;
    }
#endif
    return passed;
}

TCG_API int32_t tcg_verify_effect_tree(
    const TcgEffNode* nodes,
    size_t node_count,
    const uint32_t* child_indices,
    size_t child_index_count,
    uint32_t root_idx,
    uint64_t budget_mask,
    uint64_t budget_cost,
    TcgTreeVerdict* out_verdict) {
    if (!nodes || !out_verdict || node_count == 0 || root_idx >= node_count) {
        return -1;
    }
    std::memset(out_verdict, 0, sizeof(TcgTreeVerdict));

    /* Validate node structure & child index bounds upfront. */
    for (size_t i = 0; i < node_count; ++i) {
        const TcgEffNode& nd = nodes[i];
        if (nd.kind != TCG_NODE_LEAF && nd.kind != TCG_NODE_OP) {
            return -2;
        }
        if (nd.lock_kind != TCG_LOCK_EMPTY && nd.lock_kind != TCG_LOCK_SPAN) {
            return -3;
        }
        if (nd.kind == TCG_NODE_LEAF && nd.child_count != 0) {
            return -4;
        }
        if (nd.child_count > 0) {
            if (!child_indices) {
                return -5;
            }
            const size_t start = nd.first_child;
            const size_t cnt = nd.child_count;
            if (start > child_index_count || cnt > child_index_count - start) {
                return -6;
            }
            for (size_t c = 0; c < cnt; ++c) {
                if (child_indices[start + c] >= node_count) {
                    return -7;
                }
            }
        }
    }

    /* 1. Iterative post-order DFS with cycle detection for bottom-up treeCapSummary. */
    std::vector<uint8_t> color(node_count, 0); /* 0=unvisited, 1=active, 2=done */
    std::vector<uint64_t> sum_mask(node_count, 0);
    std::vector<uint64_t> sum_cost(node_count, 0);
    std::vector<uint8_t> ovf(node_count, 0);

    struct Frame {
        uint32_t idx;
        uint32_t next_child;
    };
    std::vector<Frame> stack;
    stack.reserve(node_count);
    stack.push_back({root_idx, 0});
    color[root_idx] = 1;

    while (!stack.empty()) {
        Frame& top = stack.back();
        const TcgEffNode& nd = nodes[top.idx];
        if (nd.kind == TCG_NODE_OP && top.next_child < nd.child_count) {
            const uint32_t cidx = child_indices[nd.first_child + top.next_child];
            top.next_child++;
            if (color[cidx] == 1) {
                /* Cycle detected: fail closed */
                return -8;
            }
            if (color[cidx] == 0) {
                color[cidx] = 1;
                stack.push_back({cidx, 0});
            }
        } else {
            uint64_t m = nd.cap_mask;
            uint64_t c = nd.cap_cost;
            uint8_t is_ovf = 0;
            if (nd.kind == TCG_NODE_OP) {
                uint64_t child_mask = 0;
                uint64_t child_max_cost = 0;
                for (uint32_t k = 0; k < nd.child_count; ++k) {
                    const uint32_t cidx = child_indices[nd.first_child + k];
                    child_mask |= sum_mask[cidx];
                    if (sum_cost[cidx] > child_max_cost) {
                        child_max_cost = sum_cost[cidx];
                    }
                    is_ovf |= ovf[cidx];
                }
                m |= child_mask;
                if (c > std::numeric_limits<uint64_t>::max() - child_max_cost) {
                    is_ovf = 1;
                    c = std::numeric_limits<uint64_t>::max();
                } else {
                    c += child_max_cost;
                }
            }
            sum_mask[top.idx] = m;
            sum_cost[top.idx] = c;
            ovf[top.idx] = is_ovf;
            color[top.idx] = 2;
            stack.pop_back();
        }
    }

    const uint64_t root_mask = sum_mask[root_idx];
    const uint64_t root_cost = sum_cost[root_idx];
    const uint8_t root_ovf = ovf[root_idx];
    const uint8_t cap_ok =
        (!root_ovf && scalar_cap_le(root_mask, root_cost, budget_mask, budget_cost)) ? 1u : 0u;

    /* 2. Iterative pre-order DFS for top-down LockGrade strict ascendancy check. */
    struct LockFrame {
        uint32_t idx;
        LockState prefix;
    };
    std::vector<LockFrame> lstack;
    lstack.reserve(node_count);
    lstack.push_back({root_idx, {TCG_LOCK_EMPTY, 0, 0}});
    uint8_t lock_ok = 1u;

    while (!lstack.empty() && lock_ok) {
        const LockFrame cur = lstack.back();
        lstack.pop_back();
        const TcgEffNode& nd = nodes[cur.idx];
        const LockState step = {nd.lock_kind, nd.lock_lo, nd.lock_hi};
        LockState next_lock = {TCG_LOCK_EMPTY, 0, 0};
        if (!lock_seq(cur.prefix, step, &next_lock)) {
            lock_ok = 0u;
            break;
        }
        if (nd.kind == TCG_NODE_OP) {
            for (uint32_t k = 0; k < nd.child_count; ++k) {
                const uint32_t cidx = child_indices[nd.first_child + k];
                lstack.push_back({cidx, next_lock});
            }
        }
    }

    out_verdict->summary_mask = root_mask;
    out_verdict->summary_cost = root_cost;
    out_verdict->cap_ok = cap_ok;
    out_verdict->lock_ok = lock_ok;
    out_verdict->cost_overflow = root_ovf;
    out_verdict->overall_ok = (cap_ok && lock_ok) ? 1u : 0u;
    return 0;
}

TCG_API int32_t tcg_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t out_digest32[32],
    char out_hex65[65]) {
    if (len > 0 && !data) {
        return -1;
    }

    uint32_t state[8] = {
        0x6a09e667u, 0xbb67ae85u, 0x3c6ef372u, 0xa54ff53au,
        0x510e527fu, 0x9b05688cu, 0x1f83d9abu, 0x5be0cd19u
    };

    size_t offset = 0;
    while (len - offset >= 64) {
        sha256_compress(state, data + offset);
        offset += 64;
    }

    uint8_t tail[128];
    std::memset(tail, 0, sizeof(tail));
    const size_t rem = len - offset;
    if (rem > 0) {
        std::memcpy(tail, data + offset, rem);
    }
    tail[rem] = 0x80u;
    const size_t pad_len = (rem < 56) ? 64 : 128;
    const uint64_t bit_len = static_cast<uint64_t>(len) * 8ULL;
    for (int i = 0; i < 8; ++i) {
        tail[pad_len - 1 - i] = static_cast<uint8_t>((bit_len >> (i * 8)) & 0xFFu);
    }

    sha256_compress(state, tail);
    if (pad_len == 128) {
        sha256_compress(state, tail + 64);
    }

    uint8_t digest[32];
    for (int i = 0; i < 8; ++i) {
        digest[i * 4 + 0] = static_cast<uint8_t>((state[i] >> 24) & 0xFFu);
        digest[i * 4 + 1] = static_cast<uint8_t>((state[i] >> 16) & 0xFFu);
        digest[i * 4 + 2] = static_cast<uint8_t>((state[i] >> 8) & 0xFFu);
        digest[i * 4 + 3] = static_cast<uint8_t>(state[i] & 0xFFu);
    }

    if (out_digest32) {
        std::memcpy(out_digest32, digest, 32);
    }
    if (out_hex65) {
        static constexpr char kHex[] = "0123456789abcdef";
        for (int i = 0; i < 32; ++i) {
            out_hex65[i * 2 + 0] = kHex[(digest[i] >> 4) & 0xFu];
            out_hex65[i * 2 + 1] = kHex[digest[i] & 0xFu];
        }
        out_hex65[64] = '\0';
    }
    return 0;
}

}  // extern "C"
