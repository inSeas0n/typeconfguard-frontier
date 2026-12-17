#ifndef TYPECONFGUARD_CORE_H
#define TYPECONFGUARD_CORE_H

#include <stddef.h>
#include <stdint.h>

#if defined(_WIN32)
#  if defined(TYPECONFGUARD_BUILDING_DLL)
#    define TCG_API __declspec(dllexport)
#  else
#    define TCG_API __declspec(dllimport)
#  endif
#else
#  define TCG_API __attribute__((visibility("default")))
#endif

#ifdef __cplusplus
extern "C" {
#endif

/* Bit positions inside packed_flags for tcg_check_boundary_batch_avx512 */
#define TCG_FLAG_SINK_CONF        (1ULL << 0)
#define TCG_FLAG_SINK_TAINT       (1ULL << 1)
#define TCG_FLAG_FORBID_REENTRANT (1ULL << 2)
#define TCG_FLAG_LOCKED           (1ULL << 3)
#define TCG_FLAG_PAYLOAD_CONF     (1ULL << 4)
#define TCG_FLAG_PAYLOAD_TAINT    (1ULL << 5)
#define TCG_FLAG_IS_REENTRANT     (1ULL << 6)

/* Node kinds for TcgEffNode */
#define TCG_NODE_LEAF 0u
#define TCG_NODE_OP   1u

/* Lock kinds for TcgEffNode */
#define TCG_LOCK_EMPTY 0u
#define TCG_LOCK_SPAN  1u

typedef struct TcgEffNode {
    uint32_t kind;
    uint32_t op_id;
    uint64_t cap_mask;
    uint64_t cap_cost;
    uint32_t lock_kind;
    uint32_t first_child;
    uint64_t lock_lo;
    uint64_t lock_hi;
    uint32_t child_count;
    uint32_t reserved;
} TcgEffNode;

typedef struct TcgTreeVerdict {
    uint64_t summary_mask;
    uint64_t summary_cost;
    uint8_t cap_ok;
    uint8_t lock_ok;
    uint8_t overall_ok;
    uint8_t cost_overflow;
    uint32_t reserved;
} TcgTreeVerdict;

/* Returns 1 if compiled with AVX-512F and supported by host CPU/OS, else 0. */
TCG_API int32_t tcg_cpu_has_avx512f(void);

/* 8-lane AVX-512F batch runtime boundary guard (type tag, IFC conf/taint, reentrancy).
 * Writes 1 (admit) or 0 (fail-closed TypeTrap) into out_ok[0..count-1].
 * Returns count of admitted calls. */
TCG_API size_t tcg_check_boundary_batch_avx512(
    const uint64_t* expected_tags,
    const uint64_t* actual_tags,
    const uint64_t* packed_flags,
    uint8_t* out_ok,
    size_t count);

/* 8-lane AVX-512F batch 64-bit CapGrade POM checker: (m & ~bm == 0) && (c <= bc).
 * Returns count of passing items. */
TCG_API size_t tcg_verify_cap_pom_batch_avx512(
    const uint64_t* req_masks,
    const uint64_t* req_costs,
    const uint64_t* budget_masks,
    const uint64_t* budget_costs,
    uint8_t* out_ok,
    size_t count);

/* 8-lane AVX-512F batch composed CapGrade POM checker:
 * ((m1 | m2) & ~bm == 0) && (c1 + c2 <= bc) with unsigned overflow rejection.
 * Returns count of passing items. */
TCG_API size_t tcg_verify_cap_mul_batch_avx512(
    const uint64_t* m1,
    const uint64_t* c1,
    const uint64_t* m2,
    const uint64_t* c2,
    const uint64_t* budget_masks,
    const uint64_t* budget_costs,
    uint8_t* out_ok,
    size_t count);

/* Iterative bottom-up flexibly graded effect-tree capability summary +
 * top-down strict ascending LockGrade deadlock-freedom verifier.
 * Returns 0 on valid structure (verdict in *out_verdict), negative on malformed input. */
TCG_API int32_t tcg_verify_effect_tree(
    const TcgEffNode* nodes,
    size_t node_count,
    const uint32_t* child_indices,
    size_t child_index_count,
    uint32_t root_idx,
    uint64_t budget_mask,
    uint64_t budget_cost,
    TcgTreeVerdict* out_verdict);

/* Deterministic FIPS 180-4 SHA-256 digest over arbitrary byte buffer.
 * Writes 32-byte digest to out_digest32 (if non-null) and 64-char hex + NUL to out_hex65 (if non-null).
 * Returns 0 on success, -1 on invalid arguments. */
TCG_API int32_t tcg_sha256_canonical(
    const uint8_t* data,
    size_t len,
    uint8_t out_digest32[32],
    char out_hex65[65]);

#ifdef __cplusplus
}
#endif

#endif /* TYPECONFGUARD_CORE_H */
