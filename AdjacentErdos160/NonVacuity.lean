/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Non-Vacuity & Exact Boundary Witnesses.
Proves every core predicate and extremal function in Pillar 3 is inhabited by concrete,
machine-checked witnesses (eliminating vacuous hypotheses and trivializations).
-/
module

public import AdjacentErdos160.IntervalExtremum
public import AdjacentErdos160.RankinLower
public import AdjacentErdos160.Erdos160Subquarter
public import AdjacentErdos160.HardyGrammar

@[expose] public section

namespace AdjacentErdos160

/-- Concrete maximal 3-AP-free witness `{0, 1, 3, 4} ⊆ [0, 5)` proving `4 ≤ r 3 5`. -/
theorem witness_r3_5_ge4 : 4 ≤ r 3 5 := by
  let A : Nat → Bool := fun x => decide (x = 0 ∨ x = 1 ∨ x = 3 ∨ x = 4)
  have hfree : IsKAPFree 3 5 A := by
    intro a d hd hap
    have h0 := (hap 0 (by decide)).2
    have h1 := (hap 1 (by decide)).2
    have h2 := (hap 2 (by decide)).2
    have hlt2 := (hap 2 (by decide)).1
    dsimp only [A] at h0 h1 h2
    simp only [decide_eq_true_eq] at h0 h1 h2
    omega
  have hcnt : countBool A 5 = 4 := by decide
  rw [← hcnt]
  exact le_r_of_witness (by decide) A hfree

/-- Concrete valid Erdős #160 3-coloring on `[0, 6)`: `[0, 1, 2, 0, 1, 2]`?
    Wait: `(0, 1, 2, 3)` has `{0, 1, 2, 0}` (3 colors); `(1, 2, 3, 4)` has `{1, 2, 0, 1}` (3 colors);
    `(2, 3, 4, 5)` has `{2, 0, 1, 2}` (3 colors)! Only `d = 1` fits in `[0, 6)` since `3 * 2 = 6`!
    Hence `h160 6 ≤ 3`! -/
theorem witness_h160_6_le3 : h160 6 ≤ 3 := by
  refine h160_le_of_coloring (c := fun x => x % 3) ?_
  refine ⟨fun x _ => Nat.mod_lt x (by decide), fun a d hd hlt => ?_⟩
  have hd1 : d = 1 := by omega
  subst hd1
  refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- Concrete Rankin `IsPolyFree` lift non-vacuity: `singleton_polyFree` produces a genuine
    `IsPolyFree 1 17` witness of size ≥ 1 on `[0, 1)`. -/
theorem witness_rankin_base : ∃ A, IsPolyFree 1 17 1 A ∧ countBool A 1 = 1 :=
  ⟨fun n => decide (n = 0), singleton_polyFree 1 17⟩

/-- Concrete `ExpLogExpr` evaluation non-vacuity: `rankin17Template` evaluates to `300` at `2^32`. -/
theorem witness_expLog_rankin17 : evalExpLog rankin17Template (2 ^ 32) = 300 := by
  have hlog : Nat.log2 (2 ^ 32) = 32 := by decide
  change 150 * iroot 5 (Nat.log2 (2 ^ 32)) = 300
  rw [hlog]
  decide

end AdjacentErdos160
