# Pillar 3: Simultaneous Adjacent-Ratio Collapse on [3,16] via Zero-Mathlib Rankin 1961, Universal Subquarter Lift for Erdos Problem #160, and a Constructive Hardy Exp-Log Anti-Lookup Barrier

- **Author:** Alexander Stephen Donahue (Independent Researcher, Spokane, Washington, USA)
- **ORCID:** [0009-0006-8168-9648](https://orcid.org/0009-0006-8168-9648) · **GitHub:** [https://github.com/0thernes](https://github.com/0thernes) · **Email:** `0_0@0thernes.art`
- **Version:** `v1.0.0` (2026-12-14) · **Status:** *Not peer reviewed*
- **Licenses:** Code (`*.lean`, `*.py`, `*.cpp`) under **Apache-2.0** (`LICENSE`); manuscript and docs under **CC-BY-4.0** (`LICENSE-DOCS`).

## Executive Summary

First zero-Mathlib Lean 4.35.0 formalization of Rankin's 1961 k=17 Behrend construction (N <= 2^(150 * floor((log_2 N)^(1/5))) * r_17(N) for all N >= 2^32), compressing the simultaneous power-window adjacent-ratio collapse range from [3, 4096] (KM) and [3, 64] (1/6) down to [3, 16] (width 14, 292.4x compression vs KM) with an asymptotic persistence vs two-index recurring-switch dichotomy; unconditional Erdos #160 prefix 2/3-reduction lifting ANY rational Roth exponent s = a/b < 1/4 to h_160(N) >= exp(c (log N)^s) (strictly past 555tery's 2/11); and a zero-Classical.choice Hardy Exp-Log anti-lookup diagonalization barrier plus monomial eventual-dominance theorem.

## Deliverables

- **AMS-LaTeX White Paper:** `paper/main.pdf` (source: `paper/main.tex`, `paper/refs.bib`, arXiv bundle: `paper/arxiv_submission.tar.gz`)
- **Isolated Palomar Statement File:** `Challenge.lean` (7 targets in `AdjacentErdos160.Palomar`)
- **Complete Proof & Axiom Audit:** `Solution.lean`, `VerifyAxioms.lean`, `AdjacentErdos160/`, `comparator.json`, `formalization.yaml`
- **Verification Receipts:** `audit_artifacts/six_kernel_report.json`, `audit_artifacts/oracle_report.json`
- **Integrity & Release Docs:** `STATEMENT_FIDELITY.md`, `CLAIMS.md`, `LIMITATIONS.md`, `REPLICATION.md`, `CITATION.cff`, `CHECKSUMS.sha256`

## Verbatim Multi-Kernel Verification Summary

| Verification Stage | Status | Exit Code | Time (s) |
| :--- | :---: | :---: | :---: |
| 1. Primary Lean 4.35.0 kernel (lake build) | PASS | `0` | 0.57 |
| Static Hygiene Scan | PASS | `0` | 0.00 |
| 2. leanchecker --fresh Solution | PASS | `0` | 86.29 |
| 3. leanchecker-paranoid --fresh Solution | PASS | `0` | 93.07 |
| 4. lean4lean --fresh Solution | N/A (4.35.0 module header) | `1` | 1.48 |
| 5a. leanexport Solution | PASS | `0` | 23.52 |
| 5b. con-leche --verified Solution.export | PASS | `0` | 17.39 |
| 6. con-ron --verified Solution.export | PASS | `0` | 12.01 |
| 7. nanoda_bin Solution.export | PASS | `0` | 63.05 |
| Challenge/Solution Exact Signature Match | PASS | `0` | 0.00 |
| Negative Tamper Test (False Bound Rejected) | PASS | `1` | 0.00 |

## Honest Boundary Notice

- **Erdos Problem #142 remains OPEN.** See `CLAIMS.md` and `LIMITATIONS.md` for full scope and verification boundaries.
- AI-assisted research and formalization disclosure is included in `LIMITATIONS.md` and the manuscript acknowledgments.
