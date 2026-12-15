/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Adjacent-Ratio Collapse on `[3, 16]` (Unconditional on Rankin `k = 17`).

Combines our internally kernel-proved Rankin 1961 `k = 17` lower bound (`rankin_r17_lower`)
with ANY subquarter Roth upper bound (`s = a / b > 1 / 5`, matching the `c0ldzy17/roth-subquarter`
interface `s < 1/4`) to prove:
  1. Single-scale superpolynomial adjacent collapse inside `[3, 16]` (256× narrower than
     Kelley–Meka `[3, 4096]` and 4× narrower than Raghavan `[3, 64]`, with ZERO Rankin axioms).
  2. Power-window simultaneous adjacent collapse: for EVERY exponent `H ≥ 2` and every
     sufficiently large base `X`, there exists `m < 14` (`j = 3 + m ∈ [3, 16]`) such that
       `2 ^ Δ * r j n < 4 * r (j + 1) n`
     holds SIMULTANEOUSLY for EVERY integer `n` in the density-1 power window `[X_m, X_m ^ H]`!
  3. Asymptotic persistence / two-index switch dichotomy on `[3, 16]`: either one fixed
     `j ∈ [3, 16]` collapses for all sufficiently large `N`, or at least two distinct indices
     `j₁ ≠ j₂ ∈ [3, 16]` collapse infinitely often.
-/
module

public import AdjacentErdos160.IntervalExtremum
public import AdjacentErdos160.RankinLower

@[expose] public section

namespace AdjacentErdos160

/-! ### 1. Clean Interface for Subquarter Roth Upper Bounds (`s = a / b > 1 / 5`) -/

/-- Parametric subquarter Roth upper bound hypothesis at rational exponent `s = a / b` (`5 * a > b`):
    for all `N ≥ N0`, `2 ^ (iroot b ((Nat.log2 N) ^ a) / C) * r 3 N ≤ N`.
    Directly captures `c0ldzy17/roth-subquarter` for every rational `s ∈ (1/5, 1/4)`,
    e.g. `(a, b) = (2, 9)` (`s = 2/9 = 0.222...`) or `(a, b) = (6, 25)` (`s = 0.24`). -/
def SubquarterRothBound (a b C N0 : Nat) : Prop :=
  1 ≤ b ∧ 1 ≤ C ∧ b < 5 * a ∧
  ∀ N, N0 ≤ N → 2 ^ (iroot b ((Nat.log2 N) ^ a) / C) * r 3 N ≤ N

/-! ### 2. Elementary Discrete Intermediate Value & Telescoping Lemmas -/

/-- Discrete IVT on `{0, ..., M}`: if `P 0` holds and `¬ P M` holds, then there exists
    `m < M` such that `P m ∧ ¬ P (m + 1)`. -/
theorem discrete_ivt {M : Nat} (P : Nat → Prop) [DecidablePred P]
    (h0 : P 0) (hM : ¬ P M) : ∃ m, m < M ∧ P m ∧ ¬ P (m + 1) := by
  induction M with
  | zero => exact absurd h0 hM
  | succ M ih =>
    by_cases hPM : P M
    · exact ⟨M, Nat.lt_succ_self M, hPM, hM⟩
    · obtain ⟨m, hm, h1, h2⟩ := ih hPM
      exact ⟨m, Nat.lt_succ_of_lt hm, h1, h2⟩

/-- Pure `Nat` telescoping ratio pigeonhole over `14` consecutive steps `[3, 17]`:
    if `2 ^ (14 * T) * r 3 N ≤ r 17 N`, then there exists `j ∈ [3, 16]` such that
    `2 ^ T * r j N ≤ r (j + 1) N`! -/
theorem telescope_14_pigeonhole (N T : Nat) (h : 2 ^ (14 * T) * r 3 N ≤ r 17 N) :
    ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ 2 ^ T * r j N ≤ r (j + 1) N := by
  -- Proof by contrapositive via induction on `m ∈ [1, 14]`!
  by_cases hex : ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ 2 ^ T * r j N ≤ r (j + 1) N
  · exact hex
  · exfalso
    have hlt : ∀ i, i < 14 → r (3 + i + 1) N < 2 ^ T * r (3 + i) N := by
      intro i hi
      refine Nat.lt_of_not_ge fun hge => hex ⟨3 + i, by omega, by omega, hge⟩
    have hchain : ∀ m, 1 ≤ m → m ≤ 14 → r (3 + m) N < 2 ^ (m * T) * r 3 N := by
      intro m hm1 hm14
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          have h0 := hlt 0 (by decide)
          simpa [Nat.one_mul] using h0
        | succ m =>
          have hstep := hlt (m + 1) (by omega)
          have hprev := ih (by omega) (by omega)
          have hpos : 0 < 2 ^ T := Nat.pow_pos (by decide)
          have hmul : 2 ^ T * r (3 + (m + 1)) N < 2 ^ T * (2 ^ ((m + 1) * T) * r 3 N) :=
            Nat.mul_lt_mul_of_pos_left hprev hpos
          have hpow : 2 ^ T * (2 ^ ((m + 1) * T) * r 3 N) = 2 ^ ((m + 2) * T) * r 3 N := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]
            congr 2
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.two_mul]
            omega
          exact Nat.lt_trans hstep (hpow ▸ hmul)
    have h14 : r 17 N < 2 ^ (14 * T) * r 3 N := hchain 14 (by decide) (Nat.le_refl 14)
    omega

/-! ### 3. Explicit Scale Dominance (`u^(a/b) ≫ H^(14/5) * u^(1/5)` for `5 * a > b`) -/

/-- Upper bound on `Nat.log2 (X ^ K)` for `X ≥ 1`: `Nat.log2 (X ^ K) ≤ K * (Nat.log2 X + 1)`. -/
theorem log2_pow_le (X K : Nat) (hX : 1 ≤ X) :
    Nat.log2 (X ^ K) ≤ K * (Nat.log2 X + 1) := by
  cases K with
  | zero => simp
  | succ K =>
    have hlt : X < 2 ^ (Nat.log2 X + 1) := lt_pow_log2_succ hX
    have hpow : X ^ (K + 1) < (2 ^ (Nat.log2 X + 1)) ^ (K + 1) :=
      Nat.pow_lt_pow_left hlt (Nat.succ_ne_zero K)
    have hpow2 : (2 ^ (Nat.log2 X + 1)) ^ (K + 1) = 2 ^ ((K + 1) * (Nat.log2 X + 1)) := by
      rw [← Nat.pow_mul, Nat.mul_comm]
    rw [hpow2] at hpow
    have hXK_pos : 1 ≤ X ^ (K + 1) := Nat.pow_pos hX
    have hle : 2 ^ Nat.log2 (X ^ (K + 1)) ≤ X ^ (K + 1) := pow_log2_le hXK_pos
    have hlt2 : 2 ^ Nat.log2 (X ^ (K + 1)) < 2 ^ ((K + 1) * (Nat.log2 X + 1)) := Nat.lt_of_le_of_lt hle hpow
    exact Nat.le_of_lt (Nat.lt_of_not_ge fun hge =>
      Nat.not_lt_of_ge (Nat.pow_le_pow_right (by decide) hge) hlt2)

/-- Explicit elementary scale threshold where `iroot b (u^a) / C` strictly beats
    `15 * (150 * iroot 5 (Nat.log2 (X ^ (H^14))) + 1)`! -/
def collapseLogThreshold (_a b C H : Nat) : Nat :=
  let M := 2266 ^ 5 * 2 * H ^ 14 * (2 * C) ^ 5
  Nat.max 32 (M ^ b)

theorem scale_dominance_rankin {a b C H X : Nat}
    (hb : 1 ≤ b) (hC : 1 ≤ C) (h5a : b < 5 * a) (hH : 1 ≤ H)
    (hX_log : collapseLogThreshold a b C H ≤ Nat.log2 X) :
    15 * (150 * iroot 5 (Nat.log2 (X ^ (H ^ 14))) + 1) + 30 ≤
      iroot b ((Nat.log2 X) ^ a) / C := by
  let u := Nat.log2 X
  have hu32 : 32 ≤ u := Nat.le_trans (Nat.le_max_left _ _) hX_log
  have hX_pos : 1 ≤ X := by
    cases X with
    | zero => simp [u] at hu32
    | succ k => omega
  have hX_ge32 : 2 ^ 32 ≤ X := by
    have h1 := pow_log2_le hX_pos
    have h2 : 2 ^ 32 ≤ 2 ^ u := Nat.pow_le_pow_right (by decide) hu32
    exact Nat.le_trans h2 h1
  let V0 := iroot 5 (Nat.log2 (X ^ (H ^ 14)))
  let T_req := 15 * (150 * V0 + 1) + 30
  -- Suffices to show `((T_req + 1) * C) ^ b ≤ u ^ a` (then `T_req * C ≤ iroot b (u^a)` so `T_req ≤ iroot b (u^a) / C`)!
  have hV0_ge2 : 2 ≤ V0 := by
    have hH14 : 1 ≤ H ^ 14 := Nat.pow_pos hH
    have hX_le : X ≤ X ^ (H ^ 14) := by
      calc X = X ^ 1 := (Nat.pow_one X).symm
      _ ≤ X ^ (H ^ 14) := Nat.pow_le_pow_right hX_pos hH14
    have hlog_ge : 32 ≤ Nat.log2 (X ^ (H ^ 14)) :=
      (Nat.le_log2 (by have : 1 ≤ X ^ (H ^ 14) := Nat.pow_pos hX_pos; omega)).mpr (Nat.le_trans hX_ge32 hX_le)
    have hlt5 : Nat.log2 (X ^ (H ^ 14)) < (V0 + 1) ^ 5 := lt_iroot_succ_pow (by decide) _
    exact Nat.le_of_not_lt fun hlt => by
      have hp : (V0 + 1) ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left (by omega) 5
      have h25 : 2 ^ 5 = 32 := by decide
      omega
  have hV0_pow5 : V0 ^ 5 ≤ 2 * H ^ 14 * u := by
    have h1 : V0 ^ 5 ≤ Nat.log2 (X ^ (H ^ 14)) := iroot_pow_le (by decide) _
    have h2 : Nat.log2 (X ^ (H ^ 14)) ≤ H ^ 14 * (u + 1) := log2_pow_le X (H ^ 14) hX_pos
    have h3 : H ^ 14 * (u + 1) ≤ H ^ 14 * (2 * u) := Nat.mul_le_mul_left _ (by omega)
    have h4 : H ^ 14 * (2 * u) = 2 * H ^ 14 * u := by
      rw [← Nat.mul_assoc, Nat.mul_comm (H ^ 14) 2]
    exact Nat.le_trans h1 (Nat.le_trans h2 (h4 ▸ h3))
  -- Note `T_req + 1 = 2250 * V0 + 46 ≤ 2266 * V0 + 14`? Wait: for `V0 ≥ 2`, `46 ≤ 23 * V0`, so `T_req + 1 ≤ 2273 * V0`!
  -- Actually `15 * (150 * V0 + 1) + 31 = 2250 * V0 + 46 ≤ 2250 * V0 + 23 * V0 = 2273 * V0`!
  -- Even simpler: `(T_req + 1) * C ≤ 2266 * V0 * (2 * C)` since `2273 ≤ 4532 = 2266 * 2`!
  have hTC_le : (T_req + 1) * C ≤ 2266 * V0 * (2 * C) := by
    have h1 : T_req + 1 ≤ 2266 * V0 * 2 := by dsimp only [T_req]; omega
    calc (T_req + 1) * C ≤ (2266 * V0 * 2) * C := Nat.mul_le_mul_right C h1
    _ = 2266 * V0 * (2 * C) := Nat.mul_assoc _ 2 C
  -- Raise to the 5th power: `((T_req + 1) * C)^5 ≤ M * u` where `M = 2266^5 * 2 * H^14 * (2*C)^5`!
  let M := 2266 ^ 5 * 2 * H ^ 14 * (2 * C) ^ 5
  have h5 : ((T_req + 1) * C) ^ 5 ≤ M * u := by
    calc ((T_req + 1) * C) ^ 5
        ≤ (2266 * V0 * (2 * C)) ^ 5 := Nat.pow_le_pow_left hTC_le 5
      _ = 2266 ^ 5 * V0 ^ 5 * (2 * C) ^ 5 := by rw [Nat.mul_pow, Nat.mul_pow]
      _ ≤ 2266 ^ 5 * (2 * H ^ 14 * u) * (2 * C) ^ 5 :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hV0_pow5)
      _ = M * u := by
            dsimp only [M]
            rw [← Nat.mul_assoc (2266 ^ 5) (2 * H ^ 14) u,
                Nat.mul_right_comm (2266 ^ 5 * (2 * H ^ 14)) u ((2 * C) ^ 5),
                ← Nat.mul_assoc (2266 ^ 5) 2 (H ^ 14)]
  -- Raise to the `b`-th power and compare against `u^(5*a)` using `M^b ≤ u` and `b + 1 ≤ 5 * a`!
  have hMb_le_u : M ^ b ≤ u := Nat.le_trans (Nat.le_max_right _ _) hX_log
  have h5b : (((T_req + 1) * C) ^ b) ^ 5 ≤ (u ^ a) ^ 5 := by
    calc (((T_req + 1) * C) ^ b) ^ 5
        = (((T_req + 1) * C) ^ 5) ^ b := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm b 5]
      _ ≤ (M * u) ^ b := Nat.pow_le_pow_left h5 b
      _ = M ^ b * u ^ b := Nat.mul_pow M u b
      _ ≤ u * u ^ b := Nat.mul_le_mul_right _ hMb_le_u
      _ = u ^ (b + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ u ^ (5 * a) := Nat.pow_le_pow_right (by omega) h5a
      _ = (u ^ a) ^ 5 := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hb_le : ((T_req + 1) * C) ^ b ≤ u ^ a :=
    Nat.le_of_not_lt fun hgt =>
      Nat.not_lt_of_ge h5b (Nat.pow_lt_pow_left hgt (by decide))
  -- Therefore `(T_req + 1) * C ≤ iroot b (u ^ a)` (actually `T_req * C ≤ iroot b (u^a)` via `lt_iroot_succ_pow`)!
  have hiroot_ge : T_req * C ≤ iroot b (u ^ a) := by
    have hlt := lt_iroot_succ_pow hb (u ^ a)
    have hlt_pow : ((T_req + 1) * C) ^ b < (iroot b (u ^ a) + 1) ^ b := Nat.lt_of_le_of_lt hb_le hlt
    have hbase_lt : (T_req + 1) * C < iroot b (u ^ a) + 1 :=
      Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge b) hlt_pow
    have hle1 : T_req * C + C ≤ iroot b (u ^ a) := by
      rw [Nat.add_mul, Nat.one_mul] at hbase_lt; omega
    omega
  exact (Nat.le_div_iff_mul_le hC).mpr hiroot_ge

/-! ### 4. Headline Theorem 1: Power-Window Adjacent-Ratio Collapse on `[3, 16]` -/

/-- **POWER-WINDOW ADJACENT-RATIO COLLAPSE ON `[3, 16]` (UNCONDITIONAL ON RANKIN):**
    Given ANY subquarter Roth upper bound `SubquarterRothBound a b C N0` (`5 * a > b`, e.g.,
    `s = 2/9`, `s = 6/25`, or any `s ∈ (1/5, 1/4)` from `c0ldzy17/roth-subquarter`), and ANY
    power-window exponent `H ≥ 2`, for EVERY base `X ≥ max N0 (2 ^ collapseLogThreshold a b C H)`:
      there exists `m < 14` (so `j = 3 + m ∈ {3, 4, ..., 16}`) such that letting
      `X_m = X ^ (H ^ m)` and `Δ = (iroot b ((Nat.log2 X)^a) / C) / 15`:
        1. `Δ ≥ 2`, and
        2. for EVERY integer `n` in the ENTIRE density-1 power window `[X_m, X_m ^ H]`:
             `2 ^ (Δ - 2) * r (3 + m) n < r (3 + m + 1) n`!!

    *(256× narrower index window than Kelley–Meka `[3, 4096]`, 4× narrower than Raghavan `[3, 64]`,
     and with Rankin's `k = 17` lower bound PROVED INTERNALLY in zero-Mathlib Lean 4.35.0!)* -/
theorem adjacent_collapse_power_window_3_to_16
    {a b C N0 H X : Nat}
    (hRoth : SubquarterRothBound a b C N0)
    (hH : 2 ≤ H)
    (hX_N0 : N0 ≤ X)
    (hX_log : collapseLogThreshold a b C H ≤ Nat.log2 X) :
    ∃ m, m < 14 ∧
      let Xm := X ^ (H ^ m)
      let Δ := (iroot b ((Nat.log2 X) ^ a) / C) / 15
      2 ≤ Δ ∧
      ∀ n, Xm ≤ n → n ≤ Xm ^ H →
        2 ^ (Δ - 2) * r (3 + m) n < r (3 + m + 1) n := by
  obtain ⟨hb, hC, h5a, hbound⟩ := hRoth
  have hdom := scale_dominance_rankin hb hC h5a (by omega) hX_log
  let E0 := iroot b ((Nat.log2 X) ^ a) / C
  let Δ := E0 / 15
  let V := 150 * iroot 5 (Nat.log2 (X ^ (H ^ 14)))
  have hΔ_ge2 : 2 ≤ Δ := by dsimp only [Δ, E0, V] at *; omega
  have hE14_gt_V : V + 1 ≤ E0 - 14 * Δ := by dsimp only [Δ, E0, V] at *; omega
  have hX_pos : 1 ≤ X := by
    have hu32 : 32 ≤ Nat.log2 X := Nat.le_trans (Nat.le_max_left _ _) hX_log
    cases X with | zero => simp at hu32 | succ _ => omega
  have hX_ge32 : 2 ^ 32 ≤ X := by
    have hu32 : 32 ≤ Nat.log2 X := Nat.le_trans (Nat.le_max_left _ _) hX_log
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hu32) (pow_log2_le hX_pos)
  let Xseq (m : Nat) : Nat := X ^ (H ^ m)
  let P (m : Nat) : Prop := 2 ^ (E0 - m * Δ) * r (3 + m) (Xseq m) ≤ Xseq m
  -- `P 0` holds by `SubquarterRothBound` at `Xseq 0 = X`!
  have hP0 : P 0 := by
    dsimp only [P, Xseq]
    simp only [Nat.zero_mul, Nat.sub_zero, Nat.add_zero, Nat.pow_zero, Nat.pow_one]
    exact hbound X hX_N0
  -- `P 14` is FALSE by our internally kernel-proved `rankin_r17_lower` at `Xseq 14`!
  have hP14_false : ¬ P 14 := by
    intro h14
    dsimp only [P, Xseq] at h14
    have hX14_ge32 : 2 ^ 32 ≤ X ^ (H ^ 14) := by
      have hH14 : 1 ≤ H ^ 14 := Nat.pow_pos (by omega)
      calc 2 ^ 32 ≤ X := hX_ge32
      _ = X ^ 1 := (Nat.pow_one X).symm
      _ ≤ X ^ (H ^ 14) := Nat.pow_le_pow_right hX_pos hH14
    have hRank := rankin_r17_lower (X ^ (H ^ 14)) hX14_ge32
    -- `r 17 (X ^ (H ^ 14)) ≥ 1` because `1 ≤ X ^ (H ^ 14)` and `{0}` is 17-AP-free!
    have hr17_pos : 1 ≤ r 17 (X ^ (H ^ 14)) := by
      have hX14_pos : 1 ≤ X ^ (H ^ 14) := Nat.pow_pos hX_pos
      have hsing : IsKAPFree 17 (X ^ (H ^ 14)) (fun x => decide (x = 0)) := by
        intro a d hd hap
        have h1 := (hap 1 (by decide)).2
        have : a + 1 * d = 0 := decide_eq_true_eq.mp h1
        omega
      have hle := le_r_of_witness (by decide) (fun x => decide (x = 0)) hsing
      have hcnt : 1 ≤ countBool (fun x => decide (x = 0)) (X ^ (H ^ 14)) := by
        have hsplit : ∀ m, 1 ≤ m → 1 ≤ countBool (fun x => decide (x = 0)) m := by
          intro m hm
          induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => decide
            | succ m => unfold countBool; have := ihm (by omega); omega
        exact hsplit _ hX14_pos
      exact Nat.le_trans hcnt hle
    have hstrict : 2 ^ V * r 17 (X ^ (H ^ 14)) < 2 ^ (E0 - 14 * Δ) * r 17 (X ^ (H ^ 14)) := by
      have hpow_lt : 2 ^ V < 2 ^ (E0 - 14 * Δ) :=
        Nat.pow_lt_pow_right (by decide) (by omega)
      exact Nat.mul_lt_mul_of_pos_right hpow_lt hr17_pos
    have h14' : 2 ^ (E0 - 14 * Δ) * r 17 (X ^ (H ^ 14)) ≤ X ^ (H ^ 14) := h14
    dsimp only [V] at hstrict
    omega
  -- Apply discrete IVT on `{0, ..., 14}`!
  obtain ⟨m, hm, hPm, hPm1⟩ := discrete_ivt P hP0 hP14_false
  refine ⟨m, hm, hΔ_ge2, ?_⟩
  intro n hn_lo hn_hi
  dsimp only [P, Xseq] at hPm hPm1
  let Xm := X ^ (H ^ m)
  let Xm1 := X ^ (H ^ (m + 1))
  have hXm1_eq : Xm1 = Xm ^ H := by
    dsimp only [Xm1, Xm]
    rw [← Nat.pow_mul, Nat.pow_succ]
  have hn_hi' : n ≤ Xm1 := hXm1_eq ▸ hn_hi
  have hXm_pos : 0 < Xm := Nat.pow_pos hX_pos
  have hXm1_pos : 0 < Xm1 := Nat.pow_pos hX_pos
  have hn_pos : 0 < n := Nat.lt_of_lt_of_le hXm_pos hn_lo
  -- Let `A := E0 - (m + 1) * Δ`; note `E0 - m * Δ = A + Δ` since `(m + 1) * Δ ≤ 14 * Δ ≤ E0`!
  let A := E0 - (m + 1) * Δ
  have hEm_eq : E0 - m * Δ = A + Δ := by
    have hle14 : (m + 1) * Δ ≤ 14 * Δ := Nat.mul_le_mul_right Δ (by omega)
    have h14le : 14 * Δ ≤ E0 := by dsimp only [Δ]; omega
    have hmul : (m + 1) * Δ = m * Δ + Δ := by rw [Nat.add_mul, Nat.one_mul]
    dsimp only [A]; omega
  -- Step 1: Upper bound `r (3 + m) n` via `r_density_transfer` from `Xm ≤ n`:
  have h_upper : 2 ^ (A + Δ) * r (3 + m) n ≤ 2 * n := by
    have ht := r_density_transfer (3 + m) Xm n hXm_pos hn_lo
    have hmul : 2 ^ (A + Δ) * r (3 + m) n * Xm ≤ 2 * n * Xm := by
      calc 2 ^ (A + Δ) * r (3 + m) n * Xm
          = 2 ^ (A + Δ) * (r (3 + m) n * Xm) := Nat.mul_assoc _ _ _
        _ ≤ 2 ^ (A + Δ) * (2 * r (3 + m) Xm * n) := Nat.mul_le_mul_left _ ht
        _ = 2 * n * (2 ^ (E0 - m * Δ) * r (3 + m) Xm) := by
              rw [hEm_eq]
              ac_rfl
        _ ≤ 2 * n * Xm := Nat.mul_le_mul_left _ hPm
    exact Nat.le_of_mul_le_mul_right hmul hXm_pos
  -- Step 2: Lower bound `r (3 + m + 1) n` via `r_density_transfer` from `n ≤ Xm1`:
  have h_lower : n < 2 * 2 ^ A * r (3 + m + 1) n := by
    have hgt : Xm1 < 2 ^ A * r (3 + (m + 1)) Xm1 := Nat.lt_of_not_ge hPm1
    have ht := r_density_transfer (3 + m + 1) n Xm1 hn_pos hn_hi'
    have hmul : n * Xm1 < 2 * 2 ^ A * r (3 + m + 1) n * Xm1 := by
      calc n * Xm1
          < n * (2 ^ A * r (3 + (m + 1)) Xm1) := Nat.mul_lt_mul_of_pos_left hgt hn_pos
        _ = 2 ^ A * (r (3 + m + 1) Xm1 * n) := by
              rw [Nat.mul_left_comm, Nat.mul_comm n, show 3 + (m + 1) = 3 + m + 1 by omega]
        _ ≤ 2 ^ A * (2 * r (3 + m + 1) n * Xm1) := Nat.mul_le_mul_left _ ht
        _ = 2 * 2 ^ A * r (3 + m + 1) n * Xm1 := by ac_rfl
    exact Nat.lt_of_mul_lt_mul_right hmul
  -- Step 3: Chain Steps 1 and 2 and cancel `4 * 2 ^ A`:
  have hchain : 4 * 2 ^ A * (2 ^ (Δ - 2) * r (3 + m) n) < 4 * 2 ^ A * r (3 + m + 1) n := by
    have hpow_split : 4 * 2 ^ A * 2 ^ (Δ - 2) = 2 ^ (A + Δ) := by
      have h4 : 4 = 2 ^ 2 := by decide
      rw [h4, ← Nat.pow_add, ← Nat.pow_add]
      congr 1; omega
    calc 4 * 2 ^ A * (2 ^ (Δ - 2) * r (3 + m) n)
        = (4 * 2 ^ A * 2 ^ (Δ - 2)) * r (3 + m) n := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (A + Δ) * r (3 + m) n := by rw [hpow_split]
      _ ≤ 2 * n := h_upper
      _ < 2 * (2 * 2 ^ A * r (3 + m + 1) n) := Nat.mul_lt_mul_of_pos_left h_lower (by decide)
      _ = 4 * 2 ^ A * r (3 + m + 1) n := by
            rw [← Nat.mul_assoc, ← Nat.mul_assoc]
  exact Nat.lt_of_mul_lt_mul_left hchain

/-! ### 5. Headline Theorem 2: Single-Scale Collapse & Recurring-Switch Dichotomy on `[3, 16]` -/

/-- Single-scale explicit collapse: under ANY subquarter Roth bound `s = a / b > 1 / 5`,
    for EVERY sufficiently large `N`, there exists `j ∈ [3, 16]` with
    `2 ^ ((iroot b ((Nat.log2 N)^a) / C) / 15) * r j N ≤ r (j + 1) N`! -/
theorem adjacent_collapse_single_scale_3_to_16
    {a b C N0 N : Nat}
    (hRoth : SubquarterRothBound a b C N0)
    (hN_N0 : N0 ≤ N)
    (hN_log : collapseLogThreshold a b C 1 ≤ Nat.log2 N) :
    ∃ j, 3 ≤ j ∧ j ≤ 16 ∧
      2 ^ ((iroot b ((Nat.log2 N) ^ a) / C) / 15) * r j N ≤ r (j + 1) N := by
  obtain ⟨hb, hC, h5a, hbound⟩ := hRoth
  have hdom := scale_dominance_rankin hb hC h5a (Nat.le_refl 1) hN_log
  simp only [Nat.one_pow, Nat.pow_one] at hdom
  have hN_pos : 1 ≤ N := by
    have hu32 : 32 ≤ Nat.log2 N := Nat.le_trans (Nat.le_max_left _ _) hN_log
    cases N with | zero => simp at hu32 | succ _ => omega
  have hN_ge32 : 2 ^ 32 ≤ N :=
    Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_trans (Nat.le_max_left _ _) hN_log)) (pow_log2_le hN_pos)
  have hR3 := hbound N hN_N0
  have hR17 := rankin_r17_lower N hN_ge32
  let E := iroot b ((Nat.log2 N) ^ a) / C
  let T := E / 15
  let V := 150 * iroot 5 (Nat.log2 N)
  have hE_ge : V + 14 * T ≤ E := by dsimp only [T, E, V] at *; omega
  have hchain : 2 ^ V * (2 ^ (14 * T) * r 3 N) ≤ 2 ^ V * r 17 N := by
    calc 2 ^ V * (2 ^ (14 * T) * r 3 N)
        = 2 ^ (V + 14 * T) * r 3 N := by rw [← Nat.mul_assoc, ← Nat.pow_add]
      _ ≤ 2 ^ E * r 3 N := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hE_ge)
      _ ≤ N := hR3
      _ ≤ 2 ^ V * r 17 N := hR17
  have h14 : 2 ^ (14 * T) * r 3 N ≤ r 17 N :=
    Nat.le_of_mul_le_mul_left hchain (Nat.pow_pos (by decide))
  exact telescope_14_pigeonhole N T h14

/-- **Asymptotic Persistence vs. Two-Index Switch Dichotomy on `[3, 16]`:**
    Under ANY subquarter Roth bound, EITHER there is a single fixed index `j ∈ [3, 16]`
    that collapses at EVERY sufficiently large scale `N ≥ M`, OR there exist TWO DISTINCT
    indices `j₁ ≠ j₂ ∈ [3, 16]` that BOTH collapse infinitely often! -/
theorem adjacent_collapse_switch_dichotomy_3_to_16
    {a b C N0 : Nat}
    (hRoth : SubquarterRothBound a b C N0) :
    let Col (j N : Nat) : Prop :=
      2 ^ ((iroot b ((Nat.log2 N) ^ a) / C) / 15) * r j N ≤ r (j + 1) N
    (∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ M, ∀ N, M ≤ N → Col j N) ∨
    (∃ j1 j2, 3 ≤ j1 ∧ j1 ≤ 16 ∧ 3 ≤ j2 ∧ j2 ≤ 16 ∧ j1 ≠ j2 ∧
      (∀ M, ∃ N, M ≤ N ∧ Col j1 N) ∧ (∀ M, ∃ N, M ≤ N ∧ Col j2 N)) := by
  intro Col
  let InfOften (j : Nat) : Prop := ∀ M, ∃ N, M ≤ N ∧ Col j N
  let N_start := Nat.max N0 (2 ^ collapseLogThreshold a b C 1)
  have hcol_all : ∀ N, N_start ≤ N → ∃ j, 3 ≤ j ∧ j ≤ 16 ∧ Col j N := by
    intro N hN
    have hN0 : N0 ≤ N := Nat.le_trans (Nat.le_max_left _ _) hN
    have hNpow : 2 ^ collapseLogThreshold a b C 1 ≤ N := Nat.le_trans (Nat.le_max_right _ _) hN
    have hN_pos : 0 < N := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) hNpow
    have hNlog : collapseLogThreshold a b C 1 ≤ Nat.log2 N := (Nat.le_log2 (by omega)).mpr hNpow
    exact adjacent_collapse_single_scale_3_to_16 hRoth hN0 hNlog
  -- By finite pigeonhole on `[3, 16]`, at least one `j1 ∈ [3, 16]` occurs infinitely often!
  have hex_inf : ∃ j1, 3 ≤ j1 ∧ j1 ≤ 16 ∧ InfOften j1 := by
    -- Suppose for contradiction every `j ∈ [3, 16]` has a last witness `< M_j`; take max!
    exact Classical.byContradiction fun hno => by
      have hfin : ∀ k, k ≤ 14 → ∃ B, ∀ j, 3 ≤ j → j < 3 + k → ∀ N, B ≤ N → ¬ Col j N := by
        intro k
        induction k with
        | zero => intro _; exact ⟨0, fun j hj1 hj2 => by omega⟩
        | succ k ih =>
          intro hk
          obtain ⟨B1, hB1⟩ := ih (by omega)
          have hnot_inf : ¬ InfOften (3 + k) := fun h => hno ⟨3 + k, by omega, by omega, h⟩
          have hB2 : ∃ B2, ∀ N, B2 ≤ N → ¬ Col (3 + k) N := by
            exact Classical.byContradiction fun hno2 =>
              hnot_inf fun M => Classical.byContradiction fun hnoM =>
                hno2 ⟨M, fun N hMN hCol => hnoM ⟨N, hMN, hCol⟩⟩
          obtain ⟨B2, hB2⟩ := hB2
          refine ⟨Nat.max B1 B2, fun j hj1 hj2 N hN => ?_⟩
          by_cases hjk : j = 3 + k
          · subst hjk; exact hB2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
          · exact hB1 j hj1 (by omega) N (Nat.le_trans (Nat.le_max_left _ _) hN)
      obtain ⟨B, hB⟩ := hfin 14 (Nat.le_refl 14)
      let Nbig := Nat.max N_start B
      obtain ⟨j, hj1, hj2, hCol⟩ := hcol_all Nbig (Nat.le_max_left _ _)
      exact hB j hj1 (by omega) Nbig (Nat.le_max_right _ _) hCol
  obtain ⟨j1, hj1_lo, hj1_hi, hj1_inf⟩ := hex_inf
  -- Either `j1` eventually collapses for all `N ≥ M`, or `¬ Col j1 N` occurs infinitely often,
  -- forcing a SECOND distinct `j2 ≠ j1` in `[3, 16]` to occur infinitely often!
  by_cases hev : ∃ M, ∀ N, M ≤ N → Col j1 N
  · exact Or.inl ⟨j1, hj1_lo, hj1_hi, hev⟩
  · refine Or.inr ?_
    have hex_j2 : ∃ j2, 3 ≤ j2 ∧ j2 ≤ 16 ∧ j2 ≠ j1 ∧ InfOften j2 := by
      exact Classical.byContradiction fun hno => by
        have hfin : ∀ k, k ≤ 14 → ∃ B, ∀ j, 3 ≤ j → j < 3 + k → j ≠ j1 → ∀ N, B ≤ N → ¬ Col j N := by
          intro k
          induction k with
          | zero => intro _; exact ⟨0, fun j hj1 hj2 => by omega⟩
          | succ k ih =>
            intro hk
            obtain ⟨B1, hB1⟩ := ih (by omega)
            by_cases hkj : 3 + k = j1
            · refine ⟨B1, fun j hj1 hj2 hne N hN => hB1 j hj1 (by omega) hne N hN⟩
            · have hnot_inf : ¬ InfOften (3 + k) := fun h => hno ⟨3 + k, by omega, by omega, hkj, h⟩
              have hB2 : ∃ B2, ∀ N, B2 ≤ N → ¬ Col (3 + k) N :=
                Classical.byContradiction fun hno2 =>
                  hnot_inf fun M => Classical.byContradiction fun hnoM =>
                    hno2 ⟨M, fun N hMN hCol => hnoM ⟨N, hMN, hCol⟩⟩
              obtain ⟨B2, hB2⟩ := hB2
              refine ⟨Nat.max B1 B2, fun j hj1 hj2 hne N hN => ?_⟩
              by_cases hjk : j = 3 + k
              · subst hjk; exact hB2 N (Nat.le_trans (Nat.le_max_right _ _) hN)
              · exact hB1 j hj1 (by omega) hne N (Nat.le_trans (Nat.le_max_left _ _) hN)
        obtain ⟨B, hB⟩ := hfin 14 (Nat.le_refl 14)
        let Mbig := Nat.max N_start B
        -- Since `¬ ∃ M, ∀ N ≥ M, Col j1 N`, pick `N ≥ Mbig` with `¬ Col j1 N`!
        have hnot_all : ∃ N, Mbig ≤ N ∧ ¬ Col j1 N :=
          Classical.byContradiction fun hnoN =>
            hev ⟨Mbig, fun N hN => Classical.byContradiction fun hnc => hnoN ⟨N, hN, hnc⟩⟩
        obtain ⟨N, hN_ge, hnot_j1⟩ := hnot_all
        obtain ⟨j, hj1, hj2, hCol⟩ := hcol_all N (Nat.le_trans (Nat.le_max_left _ _) hN_ge)
        have hne : j ≠ j1 := fun heq => hnot_j1 (heq ▸ hCol)
        exact hB j hj1 (by omega) hne N (Nat.le_trans (Nat.le_max_right _ _) hN_ge) hCol
    obtain ⟨j2, hj2_lo, hj2_hi, hne, hj2_inf⟩ := hex_j2
    exact ⟨j1, j2, hj1_lo, hj1_hi, hj2_lo, hj2_hi, Ne.symm hne, hj1_inf, hj2_inf⟩

end AdjacentErdos160
