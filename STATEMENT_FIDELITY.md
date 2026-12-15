# Statement Fidelity Audit — Pillar 3 (`03_Adjacent_Ghost_and_Erdos160`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648)
- **Version:** 1.0.0 (2026-12-14)
- **Lean Toolchain:** Lean `4.35.0` (zero Mathlib, `autoImplicit = false`, Palomar `module` headers)

## Isolated Palomar Specification

All 7 headline theorems are declared in the zero-import file `Challenge.lean`
using completely self-contained definitions (no external imports, no implicit axioms,
no division-by-zero junk values, no empty-set vacuity) and proved byte-for-byte with
matching type signatures in `Solution.lean`.

| # | Fully Qualified Target Name | Signature Match | Axiom Boundary |
| :---: | :--- | :--- | :--- |
| 1 | `AdjacentErdos160.Palomar.rankin_r17_lower` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 2 | `AdjacentErdos160.Palomar.adjacent_collapse_power_window_3_to_16` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 3 | `AdjacentErdos160.Palomar.adjacent_collapse_switch_dichotomy_3_to_16` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 4 | `AdjacentErdos160.Palomar.erdos160_prefix_two_thirds_reduction` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 5 | `AdjacentErdos160.Palomar.erdos160_subquarter_lift` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 6 | `AdjacentErdos160.Palomar.expLog_anti_lookup_barrier` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |
| 7 | `AdjacentErdos160.Palomar.monomial_eventual_dominance` | `Challenge.lean` == `Solution.lean` (byte-exact) | Standard axioms only (`<= [propext, Classical.choice, Quot.sound]`) |

## Anti-Loophole Checklist

- Zero `sorry`, `admit`, `native_decide`, `decide +native`, `bv_decide`, `partial`, `unsafe`, or custom `axiom` declarations in any proof file (intentional `by sorry` appears exclusively in the isolated problem statement file `Challenge.lean`).
- Exact signature parity between `Challenge.lean` and `Solution.lean` is checked automatically by `scripts/verify_six_kernels.py` (`7/7` PASS).
- Live negative tamper test (mutating a theorem statement to a false bound and verifying Lean kernel rejection) is executed on every audit run (PASS).
