# Honest Verification Boundaries and Limitations — Pillar 3 (`03_Adjacent_Ghost_and_Erdos160`)

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA, ORCID [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648))
- **Peer Review Status:** *Not peer reviewed.*

## Technical Boundaries

- `rankin_r17_lower`, `erdos160_prefix_two_thirds_reduction`, `expLog_anti_lookup_barrier`, and `monomial_eventual_dominance` are completely unconditional; `adjacent_collapse_*` and `erdos160_subquarter_lift` are explicitly conditional on parametric Roth upper-bound hypotheses (`SubquarterRothBound` / `GeneralRothUpper`).
- Neither Erdos Problem #142 nor the complete asymptotic determination of Erdos Problem #160 is solved.
- Bundled `lean4lean` fails with `incompatible header` on Lean 4.35.0 `module` `.olean` files and is reported honestly as `N/A`; all five other independent kernel verifiers pass.

## AI-Assistance Disclosure

Large language models assisted in proof engineering, computational verification scripting,
Lean 4 coding, and AMS-LaTeX typesetting. Every formal Lean theorem was checked by the
Lean 4.35.0 kernel and four additional independent kernel verifiers (`leanchecker`,
`leanchecker-paranoid`, `con-leche --verified`, `con-ron --verified`, and `nanoda_bin`),
and independently cross-checked by exact computational oracle scripts.
