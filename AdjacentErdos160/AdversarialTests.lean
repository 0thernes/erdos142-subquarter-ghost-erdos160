/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Adversarial Refutation & Sharpness Tests.
Refutes invalid 3-AP-free sets, invalid Erdős #160 2-colorings, oscillating non-Hardy
sequences, and verifies exact non-triviality of Rankin polynomial-freeness.
-/
module

public import AdjacentErdos160.IntervalExtremum
public import AdjacentErdos160.RankinLower
public import AdjacentErdos160.Erdos160Subquarter
public import AdjacentErdos160.HardyGrammar

@[expose] public section

namespace AdjacentErdos160

/-- Refutation 1: `{0, 1, 2}` is NOT 3-AP-free on `[0, 3)`. -/
theorem refute_all_3APFree : ¬ IsKAPFree 3 3 (fun _ => true) := by
  intro h
  exact h 0 1 (by decide) fun i hi => ⟨by omega, rfl⟩

/-- Refutation 2: No 2-coloring of `[0, 4)` satisfies `Is4APThreeColoring`! -/
theorem refute_h160_4_two_colors (c : Nat → Nat) : ¬ Is4APThreeColoring 2 4 c := by
  intro ⟨hc_lt, hc_4ap⟩
  obtain ⟨i1, i2, i3, hi1, hi2, hi3, h12, h13, h23⟩ := hc_4ap 0 1 (by decide) (by decide)
  have h1 : c (0 + i1 * 1) < 2 := hc_lt _ (by omega)
  have h2 : c (0 + i2 * 1) < 2 := hc_lt _ (by omega)
  have h3 : c (0 + i3 * 1) < 2 := hc_lt _ (by omega)
  omega

/-- Refutation 3: The parity function `n ↦ n % 2` is PROVABLY EXCLUDED from `ExpLogExpr`! -/
theorem refute_parity_in_expLog : ¬ ∃ e : ExpLogExpr, ∀ x, evalExpLog e x = x % 2 :=
  oscillating_not_expLog (fun x => x % 2) 1 2 (by decide) (by decide)

/-- Refutation 4: Degree-2 polynomial progression `u(t) = t^2` (`0, 1, 4, 9, 16`) IS degree `≤ 2`
    yet NOT degree `≤ 1`, confirming `IsPolyFree 2` strictly strengthens `IsPolyFree 1`! -/
theorem refute_squares_polyFree2 :
    ¬ IsPolyFree 2 5 17 (fun x => decide (x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 9 ∨ x = 16)) := by
  intro hpf
  let u : Nat → Nat := fun t => t * t
  have hu : ∀ t, t < 5 → u t < 17 ∧ decide (u t = 0 ∨ u t = 1 ∨ u t = 4 ∨ u t = 9 ∨ u t = 16) = true := by
    intro t ht
    match t with
    | 0 => exact ⟨by decide, by decide⟩
    | 1 => exact ⟨by decide, by decide⟩
    | 2 => exact ⟨by decide, by decide⟩
    | 3 => exact ⟨by decide, by decide⟩
    | 4 => exact ⟨by decide, by decide⟩
  have hdeg : IsPolyDegLe 2 5 (fun t => (u t : Int)) := by
    intro t ht
    have ht' : t = 0 ∨ t = 1 := by omega
    rcases ht' with rfl | rfl <;> decide
  have h1 := hpf u hu hdeg 1 (by decide)
  dsimp only [u] at h1
  omega

end AdjacentErdos160
