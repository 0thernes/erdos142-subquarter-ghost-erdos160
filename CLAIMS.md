# Claims Ledger — Pillar 3 (`03_Adjacent_Ghost_and_Erdos160`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Status:** *Not peer reviewed.* Preprint + machine-checked formalization (`v1.0.0`, 2026-12-14).
- **Global Benchmark Matrix Rows Addressed:** M01/M02, M06/M36, M07, M29, M33

## A. Machine-Checked Lean 4.35.0 Kernel Theorems (Zero Mathlib)

- `rankin_r17_lower`: unconditional Rankin 1961 lower bound at `k = 17` for every `N >= 2^32` (zero axioms on Rankin).
- `adjacent_collapse_power_window_3_to_16`: conditional on `SubquarterRothBound(a,b,C,N0)` with `a/b > 1/5`, proves simultaneous power-window ratio collapse `2^(Delta - 2) * r_{3+m}(n) < r_{3+m+1}(n)` for some `m < 14` (`j in [3, 16]`).
- `adjacent_collapse_switch_dichotomy_3_to_16`: asymptotic persistence vs two-index recurring-switch dichotomy on `[3, 16]`.
- `erdos160_prefix_two_thirds_reduction`: unconditional `2 * floor(N/3) <= k * r_3(2 * floor(N/3))` for every 4-AP 3-coloring.
- `erdos160_subquarter_lift`: universal rational-exponent lift from `GeneralRothUpper(a,b,C,N0)` to `2^(floor((log_2 N - 1)^(a/b)/C)) <= k` for all `a/b < 1/4`.
- `expLog_anti_lookup_barrier`: purely constructive (`[propext, Quot.sound]`, zero `Classical.choice`) anti-lookup diagonalization barrier for bounded-complexity positive-cone Hardy Exp-Log expressions.
- `monomial_eventual_dominance`: explicit eventual dominance between rational-power log monomials (`[propext, Classical.choice, Quot.sound]`).

## B. Independent Exact Computational Certificates and Oracle Checks

- `scripts/oracle_verify.py` (`audit_artifacts/oracle_report.json`): independent Python verification of 300 randomized 4-level Leibniz convexity trials, base sweep b in [2, 500], exact brute-force tables of `r_3(N)` and `h_160(N)` for 1 <= N <= 15, and Exp-Log diagonalization tests (all PASS).

## C. Explicit Non-Claims (Open Problems)

- **Erdos Problem #142 remains OPEN.** Nothing in this package claims an asymptotic formula for integer `r_k(N)`.
- No external peer review, journal acceptance, or unissued DOI is claimed.
