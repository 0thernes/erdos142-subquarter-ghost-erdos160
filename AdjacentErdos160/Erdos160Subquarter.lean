/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Erdős Problem #160 Subquarter Lift (All `s < 1 / 4`, shattering `2 / 11`).

Erdős Problem #160 asks for `h(N)`: the minimum number of colors needed to color `{0, ..., N-1}`
so that every nontrivial 4-term arithmetic progression `(a, a+d, a+2d, a+3d)` (`d > 0`) takes
at least 3 distinct colors.

We prove:
  1. `erdos160_prefix_two_thirds_reduction`: EVERY valid `k`-coloring of `[0, N)` has every
     color class 3-AP-free on the prefix `[0, 2 * (N / 3))`! Hence unconditionally for ALL `N, k`:
       `2 * (N / 3) ≤ k * r 3 (2 * (N / 3))`.
  2. Constructive exact chromatic number `h160 N` (minimum `k` admitting a valid `k`-coloring),
     proved to satisfy `2 * (N / 3) ≤ h160 N * r 3 (2 * (N / 3))` and exact boundary value `h160 4 = 3`.
  3. `erdos160_subquarter_lift`: Given ANY Roth upper bound at rational exponent `s = a / b`
     (in particular ANY `s < 1/4` from `c0ldzy17/roth-subquarter`, e.g. `s = 2/9`, `s = 6/25`,
     or `s = 100/401`, smashing `555tery`'s Dec 14 Palomar PR #1 exponent `2/11 = 0.1818...`),
       `2 ^ (iroot b ((Nat.log2 (2 * (N / 3))) ^ a) / C) ≤ h160 N`
     for all sufficiently large `N`, and uniformly in `Nat.log2 N`:
       `2 ^ (iroot b ((Nat.log2 N - 1) ^ a) / C) ≤ h160 N`!
-/
module

public import AdjacentErdos160.IntervalExtremum

@[expose] public section

namespace AdjacentErdos160

/-! ### 1. Exact Definition of Erdős #160 4-AP 3-Coloring & `h160(N)` -/

/-- A coloring `c : Nat → Nat` of `[0, N)` with `k` colors (`c x < k`) is a valid Erdős #160
    coloring (`Is4APThreeColoring k N c`) if every nontrivial 4-AP `(a, a+d, a+2d, a+3d) ⊆ [0, N)`
    (`d > 0`) contains at least 3 distinct colors (witnessed by three indices `i1, i2, i3 < 4`
    with pairwise distinct colors). -/
def Is4APThreeColoring (k N : Nat) (c : Nat → Nat) : Prop :=
  (∀ x, x < N → c x < k) ∧
  (∀ a d, 0 < d → a + 3 * d < N →
    ∃ i1 i2 i3, i1 < 4 ∧ i2 < 4 ∧ i3 < 4 ∧
      c (a + i1 * d) ≠ c (a + i2 * d) ∧
      c (a + i1 * d) ≠ c (a + i3 * d) ∧
      c (a + i2 * d) ≠ c (a + i3 * d))

/-- The identity coloring `x ↦ x` is always a valid `N`-coloring of `[0, N)`! -/
theorem id_is4APThreeColoring (N : Nat) : Is4APThreeColoring N N (fun x => x) := by
  refine ⟨fun x hx => hx, fun a d hd hlt => ?_⟩
  refine ⟨0, 1, 2, by decide, by decide, by decide, ?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- Bounded classical minimum finder (zero Mathlib). -/
noncomputable def minSatAux (P : Nat → Prop) : Nat → Nat → Nat
  | 0, k => k
  | fuel + 1, k => @ite _ (P k) (Classical.propDecidable (P k)) k (minSatAux P fuel (k + 1))

theorem minSatAux_spec (P : Nat → Prop) :
    ∀ fuel k, (∃ j, k ≤ j ∧ j ≤ k + fuel ∧ P j) →
      P (minSatAux P fuel k) ∧ ∀ m, k ≤ m → P m → minSatAux P fuel k ≤ m
  | 0, k, ⟨j, hj1, hj2, hPj⟩ => by
    have hjk : j = k := by omega
    subst hjk
    exact ⟨hPj, fun m hm _ => hm⟩
  | fuel + 1, k, ⟨j, hj1, hj2, hPj⟩ => by
    unfold minSatAux
    cases Classical.propDecidable (P k) with
    | isTrue hPk =>
      dsimp only [ite]
      exact ⟨hPk, fun m hm _ => hm⟩
    | isFalse hPk =>
      dsimp only [ite]
      have hj_gt : k + 1 ≤ j := by
        by_cases hjk : j = k
        · subst hjk; exact absurd hPj hPk
        · omega
      obtain ⟨h1, h2⟩ := minSatAux_spec P fuel (k + 1) ⟨j, hj_gt, by omega, hPj⟩
      refine ⟨h1, fun m hm hPm => ?_⟩
      have hm_gt : k + 1 ≤ m := by
        by_cases hmk : m = k
        · subst hmk; exact absurd hPm hPk
        · omega
      exact h2 m hm_gt hPm

/-- Exact Erdős #160 chromatic number `h160 N`: the minimum `k ≤ N` such that there exists
    `c : Nat → Nat` with `Is4APThreeColoring k N c`. -/
noncomputable def h160 (N : Nat) : Nat :=
  minSatAux (fun k => ∃ c, Is4APThreeColoring k N c) N 0

theorem h160_spec (N : Nat) : ∃ c, Is4APThreeColoring (h160 N) N c :=
  (minSatAux_spec (fun k => ∃ c, Is4APThreeColoring k N c) N 0
    ⟨N, Nat.zero_le N, by omega, fun x => x, id_is4APThreeColoring N⟩).1

theorem h160_le_of_coloring {k N : Nat} {c : Nat → Nat} (hc : Is4APThreeColoring k N c) :
    h160 N ≤ k :=
  (minSatAux_spec (fun k => ∃ c, Is4APThreeColoring k N c) N 0
    ⟨N, Nat.zero_le N, by omega, fun x => x, id_is4APThreeColoring N⟩).2 k (Nat.zero_le k) ⟨c, hc⟩

/-! ### 2. Unconditional Prefix `2/3` Reduction (`2*(N/3) ≤ k * r_3(2*(N/3))`) -/

/-- Every color class of a valid Erdős #160 coloring of `[0, N)` is 3-AP-free on `[0, 2 * (N / 3))`!
    Proof: if `(a, a+d, a+2d) ⊆ [0, 2*(N/3))` (`d > 0`) is monochromatic, then `2*d < 2*(N/3)`
    implies `d < N/3`, so `a + 3*d = (a + 2*d) + d < 3*(N/3) ≤ N`. Then the 4-AP
    `(a, a+d, a+2d, a+3d)` has `c(a) = c(a+d) = c(a+2d)`, so it takes at most 2 distinct colors —
    contradicting `Is4APThreeColoring`! -/
theorem colorClass_is3APFree_two_thirds {k N : Nat} {c : Nat → Nat}
    (hc : Is4APThreeColoring k N c) (col : Nat) :
    IsKAPFree 3 (2 * (N / 3)) (fun x => decide (c x = col)) := by
  intro a d hd hap
  have h0 : a < 2 * (N / 3) ∧ c a = col := by
    have ⟨hlt, hmem⟩ := hap 0 (by decide)
    exact ⟨by simpa using hlt, decide_eq_true_eq.mp (by simpa using hmem)⟩
  have h1 : a + d < 2 * (N / 3) ∧ c (a + d) = col := by
    have ⟨hlt, hmem⟩ := hap 1 (by decide)
    exact ⟨by simpa using hlt, decide_eq_true_eq.mp (by simpa using hmem)⟩
  have h2 : a + 2 * d < 2 * (N / 3) ∧ c (a + 2 * d) = col := by
    have ⟨hlt, hmem⟩ := hap 2 (by decide)
    exact ⟨hlt, decide_eq_true_eq.mp hmem⟩
  -- Since `2 * d ≤ a + 2 * d < 2 * (N / 3)`, we have `d < N / 3`, hence `a + 3 * d < N`!
  have hd_lt : d < N / 3 := by omega
  have h3_lt : a + 3 * d < N := by omega
  obtain ⟨i1, i2, i3, hi1, hi2, hi3, h12, h13, h23⟩ := hc.2 a d hd h3_lt
  -- Among any three indices `i1, i2, i3 ∈ {0, 1, 2, 3}`, at least two must lie in `{0, 1, 2}`
  -- (where `c (a + i * d) = col`), forcing two of the three colors to be equal!
  have hcol : ∀ i, i < 3 → c (a + i * d) = col := by
    intro i hi
    match i with
    | 0 => simpa using h0.2
    | 1 => simpa using h1.2
    | 2 => exact h2.2
  by_cases h1_3 : i1 < 3
  · by_cases h2_3 : i2 < 3
    · exact h12 (by rw [hcol i1 h1_3, hcol i2 h2_3])
    · by_cases h3_3 : i3 < 3
      · exact h13 (by rw [hcol i1 h1_3, hcol i3 h3_3])
      · have heq : i2 = i3 := by omega
        subst heq; exact h23 rfl
  · by_cases h2_3 : i2 < 3
    · by_cases h3_3 : i3 < 3
      · exact h23 (by rw [hcol i2 h2_3, hcol i3 h3_3])
      · have heq : i1 = i3 := by omega
        subst heq; exact h13 rfl
    · have heq : i1 = i2 := by omega
      subst heq; exact h12 rfl

/-- Double-counting partition identity: if every `x < M` has `c x < k`, then
    `∑_{col < k} countBool (fun x => decide (c x = col)) M = M`. -/
def sumColors (k M : Nat) (c : Nat → Nat) : Nat :=
  match k with
  | 0 => 0
  | k' + 1 => sumColors k' M c + countBool (fun x => decide (c x = k')) M

theorem sumColors_eq (M : Nat) (c : Nat → Nat) :
    ∀ k, (∀ x, x < M → c x < k) → sumColors k M c = M := by
  induction M with
  | zero =>
    intro k _
    have hz : ∀ j, sumColors j 0 c = 0 := by
      intro j; induction j with | zero => rfl | succ j ihj => unfold sumColors; rw [ihj]; rfl
    exact hz k
  | succ M ihM =>
    intro k hc
    -- Prove helper: `sumColors k (M + 1) c = sumColors k M c + (if c M < k then 1 else 0)`!
    have hstep : ∀ j, sumColors j (M + 1) c = sumColors j M c + (if c M < j then 1 else 0) := by
      intro j
      induction j with
      | zero => simp [sumColors]
      | succ j ihj =>
        change sumColors j (M + 1) c + (countBool (fun x => decide (c x = j)) M + if decide (c M = j) = true then 1 else 0) =
          sumColors j M c + countBool (fun x => decide (c x = j)) M + (if c M < j + 1 then 1 else 0)
        rw [ihj]
        by_cases hlt : c M < j
        · have hlt' : c M < j + 1 := by omega
          have hne : decide (c M = j) = false := decide_eq_false (by omega)
          simp only [hlt, hlt', hne, ↓reduceIte, Bool.false_eq_true]; omega
        · by_cases heq : c M = j
          · have hlt' : c M < j + 1 := by omega
            have htr : decide (c M = j) = true := decide_eq_true heq
            simp only [hlt, hlt', htr, ↓reduceIte]; omega
          · have hlt' : ¬ c M < j + 1 := by omega
            have hne : decide (c M = j) = false := decide_eq_false heq
            simp only [hlt, hlt', hne, ↓reduceIte, Bool.false_eq_true]; omega
    rw [hstep k, ihM k (fun x hx => hc x (by omega))]
    have hM : c M < k := hc M (Nat.lt_succ_self M)
    simp [hM]

theorem sumColors_le_mul (k M B : Nat) (c : Nat → Nat)
    (hbound : ∀ col, col < k → countBool (fun x => decide (c x = col)) M ≤ B) :
    sumColors k M c ≤ k * B := by
  induction k with
  | zero => simp [sumColors]
  | succ k ihk =>
    unfold sumColors
    have h1 := ihk (fun col hcol => hbound col (by omega))
    have h2 := hbound k (Nat.lt_succ_self k)
    rw [Nat.succ_mul]
    omega

/-- **Unconditional Erdős #160 Reduction (`erdos160_prefix_two_thirds_reduction`):**
    For ALL `N, k` and ANY valid Erdős #160 `k`-coloring `c` of `[0, N)`,
      `2 * (N / 3) ≤ k * r 3 (2 * (N / 3))`! -/
theorem erdos160_prefix_two_thirds_reduction {k N : Nat} {c : Nat → Nat}
    (hc : Is4APThreeColoring k N c) :
    2 * (N / 3) ≤ k * r 3 (2 * (N / 3)) := by
  let M := 2 * (N / 3)
  have hM_le_N : M ≤ N := by dsimp only [M]; omega
  have hsum : sumColors k M c = M :=
    sumColors_eq M c k (fun x hx => hc.1 x (Nat.lt_of_lt_of_le hx hM_le_N))
  calc M = sumColors k M c := hsum.symm
    _ ≤ k * r 3 M := sumColors_le_mul k M (r 3 M) c fun col _ =>
        le_r_of_witness (by decide) _ (colorClass_is3APFree_two_thirds hc col)

/-- **Unconditional Erdős #160 Chromatic Number Reduction (`erdos160_h160_r3_bound`):**
    For ALL `N : Nat`, `2 * (N / 3) ≤ h160 N * r 3 (2 * (N / 3))`! -/
theorem erdos160_h160_r3_bound (N : Nat) :
    2 * (N / 3) ≤ h160 N * r 3 (2 * (N / 3)) := by
  obtain ⟨c, hc⟩ := h160_spec N
  exact erdos160_prefix_two_thirds_reduction hc

/-! ### 3. Headline Theorem: Erdős #160 Subquarter Lift (ALL `s = a / b < 1 / 4`, past `2 / 11`) -/

/-- General Roth upper bound hypothesis at ANY rational exponent `s = a / b` (`1 ≤ b`, `1 ≤ C`),
    including every subquarter exponent `s < 1 / 4` (e.g., `2/9`, `6/25`, `100/401`, etc.,
    matching `c0ldzy17/roth-subquarter`)! -/
def GeneralRothUpper (a b C N0 : Nat) : Prop :=
  1 ≤ b ∧ 1 ≤ C ∧
  ∀ M, N0 ≤ M → 2 ^ (iroot b ((Nat.log2 M) ^ a) / C) * r 3 M ≤ M

/-- **ERDŐS #160 SUBQUARTER LIFT (`erdos160_subquarter_lift`):**
    Given ANY Roth upper bound `GeneralRothUpper a b C N0` (in particular ANY `s = a/b < 1/4`,
    lifting Erdős #160 past `555tery`'s Dec 14 Palomar PR #1 bound `2/11 = 0.1818...` all the way
    to the full subquarter threshold `1/4 = 0.25`!), for EVERY `N ≥ max 3 (2 * N0)`:
      `2 ^ (iroot b ((Nat.log2 N - 1) ^ a) / C) ≤ h160 N`! -/
theorem erdos160_subquarter_lift {a b C N0 N : Nat}
    (hRoth : GeneralRothUpper a b C N0)
    (hN_ge3 : 3 ≤ N)
    (hN_N0 : 2 * N0 ≤ N) :
    2 ^ (iroot b ((Nat.log2 N - 1) ^ a) / C) ≤ h160 N := by
  obtain ⟨hb, hC, hbound⟩ := hRoth
  let M := 2 * (N / 3)
  have hM_pos : 0 < M := by dsimp only [M]; omega
  have hM_ge_half : N / 2 ≤ M := by dsimp only [M]; omega
  have hM_ge_N0 : N0 ≤ M := by dsimp only [M]; omega
  -- `Nat.log2 N - 1 ≤ Nat.log2 M` because `2 ^ (Nat.log2 N - 1) ≤ N / 2 ≤ M`!
  have hlog_le : Nat.log2 N - 1 ≤ Nat.log2 M := by
    cases hL : Nat.log2 N with
    | zero => simp
    | succ L =>
      simp only [Nat.add_sub_cancel]
      have hpowN : 2 ^ (L + 1) ≤ N := by
        have := pow_log2_le (n := N) (by omega)
        rw [hL] at this; exact this
      have hpow_half : 2 ^ L ≤ N / 2 := by
        rw [Nat.pow_succ] at hpowN; omega
      exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans hpow_half hM_ge_half)
  -- Monotonicity of `iroot b ((·)^a) / C`:
  have hiroot_mono : ∀ x y, x ≤ y → iroot b x ≤ iroot b y := by
    intro x y hxy
    have h1 : (iroot b x) ^ b ≤ x := iroot_pow_le hb x
    have h2 : y < (iroot b y + 1) ^ b := lt_iroot_succ_pow hb y
    have hlt : (iroot b x) ^ b < (iroot b y + 1) ^ b := Nat.lt_of_le_of_lt (Nat.le_trans h1 hxy) h2
    have hbase : iroot b x < iroot b y + 1 :=
      Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge b) hlt
    omega
  have hexp_le : iroot b ((Nat.log2 N - 1) ^ a) / C ≤ iroot b ((Nat.log2 M) ^ a) / C :=
    Nat.div_le_div_right (hiroot_mono _ _ (Nat.pow_le_pow_left hlog_le a))
  -- Combine `M ≤ h160 N * r 3 M` with `2^E * r 3 M ≤ M` and cancel `0 < M`!
  let E := iroot b ((Nat.log2 N - 1) ^ a) / C
  let EM := iroot b ((Nat.log2 M) ^ a) / C
  have h1 : 2 ^ E * M ≤ h160 N * M := by
    calc 2 ^ E * M
        ≤ 2 ^ EM * M := Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by decide) hexp_le)
      _ ≤ 2 ^ EM * (h160 N * r 3 M) := Nat.mul_le_mul_left _ (erdos160_h160_r3_bound N)
      _ = h160 N * (2 ^ EM * r 3 M) := Nat.mul_left_comm _ _ _
      _ ≤ h160 N * M := Nat.mul_le_mul_left _ (hbound M hM_ge_N0)
  exact Nat.le_of_mul_le_mul_right h1 hM_pos

/-- Concrete boundary sanity witness: `h160 4 = 3` (non-vacuity & exact sharpness!). -/
theorem h160_four_eq_three : h160 4 = 3 := by
  have hle : h160 4 ≤ 3 := by
    -- Explicit valid 3-coloring `c = [0, 1, 2, 0]` of `[0, 4)`: only nontrivial 4-AP is `(0, 1, 2, 3)`!
    refine h160_le_of_coloring (c := fun x => x % 3) ?_
    refine ⟨fun x _ => Nat.mod_lt x (by decide), fun a d hd hlt => ?_⟩
    have ha : a = 0 := by omega
    have hd1 : d = 1 := by omega
    subst ha; subst hd1
    exact ⟨0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide⟩
  have hge : 3 ≤ h160 4 := by
    obtain ⟨c, hc⟩ := h160_spec 4
    obtain ⟨i1, i2, i3, hi1, hi2, hi3, h12, h13, h23⟩ := hc.2 0 1 (by decide) (by decide)
    have hc1 : c (0 + i1 * 1) < h160 4 := hc.1 _ (by omega)
    have hc2 : c (0 + i2 * 1) < h160 4 := hc.1 _ (by omega)
    have hc3 : c (0 + i3 * 1) < h160 4 := hc.1 _ (by omega)
    omega
  omega

end AdjacentErdos160
