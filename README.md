# Zero-Mathlib Rankin `k = 17` Lower Bound, `[3, 16]` Power-Window Adjacent-Ratio Collapse, Erdős #160 Subquarter Lift, and Hardy Exp-Log Anti-Lookup Barrier

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Release Version:** `v1.0.0` (Zenodo DOI [`10.5281/zenodo.25225171`](https://doi.org/10.5281/zenodo.25225171) · SWHID `swh:1:snp:12029ed80bf1e06bdf171c06baf83ae3a7b0cdc8`) · **Status:** *Not peer reviewed*
- **License:** **Apache-2.0** (`LICENSE` governs the entire repository snapshot, including code, documentation, and included manuscript files).

## Scope & Selected Palomar Targets (`comparator.json`, 7 declarations)

1. `rankin_r17_lower` (**Unconditional, formalizes Rankin 1961** `doi:10.1017/S0080454100007792`): Proves from scratch in zero-Mathlib Lean 4.35.0 that for every `N ≥ 2^32`, `N ≤ 2^(150 * ⌊(log_2 N)^(1/5)⌋) * r_17(N)`.
2. `adjacent_collapse_power_window_3_to_16` (**Parametric on `SubquarterRothBound`**): Given any Roth 3-AP upper bound with rational exponent `a/b > 1/5`, proves simultaneous adjacent-ratio collapse `2^(Δ - 2) * r_{3+m}(n) < r_{3+m+1}(n)` across an entire power window `[X_m, X_m^H]` for some index `3 + m ∈ [3, 16]` (unconditional on Rankin `k = 17`; numerically compressing the index range vs. `[3, 4096]` at `1/12` and `[3, 64]` at `1/6`).
3. `adjacent_collapse_switch_dichotomy_3_to_16` (**Parametric on `SubquarterRothBound`**): Proves the asymptotic persistence vs. two-index switch dichotomy inside `[3, 16]`.
4. `erdos160_prefix_two_thirds_reduction` (**Unconditional**): Proves `2 * (N / 3) ≤ k * r_3(2 * (N / 3))` for every 4-AP 3-coloring `c : [0, N) → [0, k)` (Erdős Problem #160).
5. `erdos160_subquarter_lift` (**Parametric on `GeneralRothUpper`**): Lifts any rational-exponent Roth upper bound `s = a/b` (including all `s < 1/4`) to `2^(⌊(log_2 (2*(N/3)))^(a/b)⌋ / C) ≤ k` for every 4-AP 3-coloring of `[0, N)`.
6. `expLog_anti_lookup_barrier` (**Unconditional, zero `Classical.choice`**): Constructive diagonalization barrier showing no single bounded positive-cone Hardy Exp-Log expression (`ExpLogExpr`) can represent arbitrary finite-lookup modifications.
7. `monomial_eventual_dominance` (**Unconditional**): Eventual dominance for bounded positive-cone Exp-Log expressions.

## Verification Summary (Local Self-Assessment)

- **Lean 4.35.0 & Multi-Kernel Self-Assessment:** Verified locally with primary Lean `4.35.0` (`lake build`), two Lean checker modes (`leanchecker --fresh`, `leanchecker-paranoid --fresh`), three independent external kernel implementations (`con-leche --verified`, `con-ron --verified`, `nanoda_bin`; bundled `lean4lean` N/A on Lean `4.35.0` `module` `.olean` files), exact kernel constant parity across `Challenge.lean` and `Solution.lean`, negative tamper rejection, and an exact Python oracle (`audit_artifacts/`).
- **Axioms:** `expLog_anti_lookup_barrier` depends strictly on `[propext, Quot.sound]` (zero `Classical.choice`); the other six selected declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, zero `admit`, zero `native_decide`, and zero custom axioms.

## Honest Boundary Notice

- **Erdős Problems #142 and #160 remain OPEN.** Targets 2, 3, and 5 take explicit parametric Roth hypotheses cleanly (compatible with external Lean 4.34.1 `s < 1/4` formalizations such as `c0ldzy17/roth-subquarter`) without claiming an independent proof of Roth's upper bound. AI assistance is disclosed; see `CLAIMS.md` and `LIMITATIONS.md`.
