# Binary Edit Distance Constant (`C_91a`) — Standalone Zero-Mathlib Lean 4.35.0 Formalization

Standalone, zero-import Lean `v4.35.0` formalization of the **subsegment alignment congruence**, **exact gap conservation (`#D = #I`)**, **even-Walsh complement invariance**, **completed-score pending-run dominance**, **geometric majorant telescoping**, and **exact rational exponent & capacity core** underlying the average binary edit-distance lower bound:

$$C_{91a} \;>\; \frac{2729}{10000} \;=\; 0.2729.$$

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Exact Verification Archive (43,071,030-state exact integer Perron–Frobenius certification):** [doi:10.5281/zenodo.25249430](https://doi.org/10.5281/zenodo.25249430)
- **Optimization Constants Catalog PR:** [teorth/optimizationproblems#876](https://github.com/teorth/optimizationproblems/pull/876)
- **License:** Apache-2.0

## Formalized Target Theorems (14 Targets, Zero Mathlib, Zero `sorry`, Zero `native_decide`)

1. `C91aBoundsCore.eq_of_prefix_same_xy` — Prefix-free property on equal consumed lengths `(xLen, yLen)`.
2. `C91aBoundsCore.lexLt_append_right` — Universal right-congruence of `LexLt` without any `gap_count` key.
3. `C91aBoundsCore.lexLt_subsegment_replace` — Universal subsegment optimality of `(cost, lex(op_tuple))`.
4. `C91aBoundsCore.xLen_add_ins_eq_yLen_add_del` — Exact conservation identity `xLen w + countIns w = yLen w + countDel w`.
5. `C91aBoundsCore.countDel_eq_countIns_of_same_len` — Equal-length corollary `#D = #I` (zero typical-set penalty for gap-direction tilt).
6. `C91aBoundsCore.spinProd_map_not_even` — Global bit-complement parity sign law for Walsh spin products.
7. `C91aBoundsCore.even_walsh_complement_invariant` — Exact invariance of even-cardinality Walsh spin products under global bit complement.
8. `C91aBoundsCore.isolated_bit_zero_sum` — Isolated independent-bit orthogonality identity.
9. `C91aBoundsCore.completed_score_transition_identities` — Exact algebraic equivalence of completed score `A = c + r` across all five frontier routes.
10. `C91aBoundsCore.pending_dominance_exact` — Exact pending-run dominance theorem justifying frontier slot clearing.
11. `C91aBoundsCore.geomCleared_telescoping` — Cleared-denominator geometric majorant telescoping identity for all horizons `N`.
12. `C91aBoundsCore.atanh_tail_denom_domination` — Odd-denominator monotonicity justifying exact rational `atanh` tail enclosures.
13. `C91aBoundsCore.certified_exponent_strictly_positive` — Kernel-checked strict exponent positivity `2*log(x) + a*log(t) > 0` at `a = 2729/10000`, `x = 1103671/10^6`, `t = 485346419/10^9`, beating prior record `0.265988`.
14. `C91aBoundsCore.arithmetic_capacity_and_margin_exact` — Exact margin `+6912/10^6`, lifted state count `86,142,059`, and 128-bit / 1536-bit integer non-overflow bounds.

## Scope Boundary

This Lean 4 repository formally proves all 14 universal combinatorial, algebraic, dominance, telescoping, and exact rational exponent/capacity theorems. The finite 43,071,030-state exact-integer transfer-matrix Perron–Frobenius contraction (`sum u_e V_to < 2^b V_i`) is verified independently across architectures in [doi:10.5281/zenodo.25249430](https://doi.org/10.5281/zenodo.25249430).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json --paranoid
```
