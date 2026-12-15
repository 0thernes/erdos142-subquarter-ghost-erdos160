module

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Core Interval Extremum `r_k(n)` and Basic Subadditivity / Density Laws

Zero-Mathlib Lean 4.35.0 foundation for `r k n` (maximum size of a `k`-AP-free subset of `[0, n)`),
integer base-2 logarithm `Nat.log2`, subadditivity, monotonicity, and the `2×` density transfer inequality.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AdjacentErdos160

/-- Count how many indices `i ∈ [0, n)` satisfy `A i = true`. -/
def countBool (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool A n + if A n then 1 else 0

theorem countBool_le (A : Nat → Bool) (n : Nat) : countBool A n ≤ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => unfold countBool; split <;> omega

theorem countBool_split (A : Nat → Bool) (x y : Nat) :
    countBool A (x + y) = countBool A x + countBool (fun i => A (x + i)) y := by
  induction y with
  | zero => simp [countBool]
  | succ y ih =>
    change countBool A (x + y) + (if A (x + y) then 1 else 0) =
      countBool A x + (countBool (fun i => A (x + i)) y + (if A (x + y) then 1 else 0))
    rw [ih, Nat.add_assoc]

theorem countBool_congr {A B : Nat → Bool} {n : Nat} (h : ∀ i, i < n → A i = B i) :
    countBool A n = countBool B n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold countBool
    rw [ih (fun i hi => h i (by omega)), h n (Nat.lt_succ_self n)]

/-- `A` avoids nontrivial `k`-term arithmetic progressions inside `[0, n)`. -/
def IsKAPFree (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i * d < n ∧ A (a + i * d) = true) → False

theorem isKAPFree_shift {A : Nat → Bool} {k n x y : Nat}
    (hf : IsKAPFree k n A) (hxy : x + y ≤ n) :
    IsKAPFree k y (fun i => A (x + i)) := by
  intro a d hd hap
  apply hf (x + a) d hd
  intro i hi
  obtain ⟨hb, ha⟩ := hap i hi
  exact ⟨by omega, by simpa [Nat.add_assoc] using ha⟩

theorem isKAPFree_mono_k {k₁ k₂ n : Nat} {A : Nat → Bool}
    (hk : k₁ ≤ k₂) (hf : IsKAPFree k₁ n A) : IsKAPFree k₂ n A := by
  intro a d hd hap
  exact hf a d hd (fun i hi => hap i (Nat.lt_of_lt_of_le hi hk))

/-- Constructive search for the largest `x ≤ b` satisfying decidable? Here `P` is a Prop on `Nat`,
    so existence of a maximum in `[0, b]` holds cleanly by induction on `b`. -/
private theorem exists_max_le (P : Nat → Prop) (h0 : P 0) (b : Nat) :
    ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x := by
  induction b with
  | zero => exact ⟨0, h0, Nat.le_refl _, fun _ _ hy => hy⟩
  | succ b ih =>
    by_cases hx : P (b + 1)
    · exact ⟨b + 1, hx, Nat.le_refl _, fun _ _ hy => hy⟩
    · obtain ⟨x, hpx, hxb, hmax⟩ := ih
      refine ⟨x, hpx, by omega, fun y hpy hyb => hmax y hpy ?_⟩
      have hne : y ≠ b + 1 := fun h => hx (h ▸ hpy)
      omega

def IsOptimalKAP (k n x : Nat) : Prop :=
  (∃ A, IsKAPFree k n A ∧ countBool A n = x) ∧
  (∀ A, IsKAPFree k n A → countBool A n ≤ x)

theorem exists_optimalKAP (k n : Nat) (hk : 0 < k) : ∃ x, IsOptimalKAP k n x := by
  have h0 : ∃ A, IsKAPFree k n A ∧ countBool A n = 0 := by
    refine ⟨fun _ => false, ?_, ?_⟩
    · intro a d _ hap
      exact Bool.false_ne_true (hap 0 hk).2
    · induction n with
      | zero => rfl
      | succ m ih => simp [countBool, ih]
  obtain ⟨x, hx, _, hmax⟩ := exists_max_le (fun x => ∃ A, IsKAPFree k n A ∧ countBool A n = x) h0 n
  exact ⟨x, hx, fun A hf => hmax _ ⟨A, hf, rfl⟩ (countBool_le A n)⟩

/-- Exact Szemerédi/Erdős–Turán interval extremum `r_k(n)` on `[0, n)` (totalized at `k = 0`). -/
noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (exists_optimalKAP k n h) else 0

theorem r_spec {k : Nat} (hk : 0 < k) (n : Nat) : IsOptimalKAP k n (r k n) := by
  simp only [r, hk, ↓reduceDIte]
  exact Classical.choose_spec (exists_optimalKAP k n hk)

theorem r_le_n (k n : Nat) : r k n ≤ n := by
  by_cases hk : 0 < k
  · obtain ⟨A, _, hc⟩ := (r_spec hk n).1
    rw [← hc]; exact countBool_le A n
  · simp [r, hk]

theorem le_r_of_witness {k n : Nat} (hk : 0 < k) (A : Nat → Bool)
    (hf : IsKAPFree k n A) : countBool A n ≤ r k n :=
  (r_spec hk n).2 A hf

theorem r_subadd (k x y : Nat) : r k (x + y) ≤ r k x + r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, hc⟩ := (r_spec hk (x + y)).1
    have hL : IsKAPFree k x A := by
      simpa using isKAPFree_shift (x := 0) (y := x) hf (by omega)
    have hR : IsKAPFree k y (fun i => A (x + i)) := isKAPFree_shift hf (Nat.le_refl _)
    rw [← hc, countBool_split]
    exact Nat.add_le_add ((r_spec hk x).2 A hL) ((r_spec hk y).2 _ hR)
  · simp [r, hk]

theorem r_mono_n (k x y : Nat) (h : x ≤ y) : r k x ≤ r k y := by
  by_cases hk : 0 < k
  · obtain ⟨A, hf, hc⟩ := (r_spec hk x).1
    let B : Nat → Bool := fun i => if i < x then A i else false
    have hB : IsKAPFree k y B := by
      intro a d hd hap
      apply hf a d hd
      intro i hi
      have hbi := (hap i hi).2
      dsimp only [B] at hbi
      by_cases hlt : a + i * d < x
      · simp only [hlt, ↓reduceIte] at hbi; exact ⟨hlt, hbi⟩
      · simp only [hlt, ↓reduceIte] at hbi; exact absurd hbi Bool.false_ne_true
    have hcnt : countBool B x = countBool A x :=
      countBool_congr (fun i hi => by simp [B, hi])
    have hsplit := countBool_split B x (y - x)
    rw [Nat.add_sub_of_le h, hcnt, hc] at hsplit
    have hle := (r_spec hk y).2 B hB
    omega
  · simp [r, hk]

theorem r_mono_k {k₁ k₂ : Nat} (hk₁ : 0 < k₁) (hk : k₁ ≤ k₂) (n : Nat) :
    r k₁ n ≤ r k₂ n := by
  obtain ⟨A, hf, hc⟩ := (r_spec hk₁ n).1
  rw [← hc]
  exact (r_spec (Nat.lt_of_lt_of_le hk₁ hk) n).2 A (isKAPFree_mono_k hk hf)

theorem r_blocks (k x y : Nat) (hx : 0 < x) : r k y * x ≤ r k x * (y + x) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases h : y ≤ x
    · exact Nat.mul_le_mul (r_mono_n k y x h) (by omega)
    · have hi := ih (y - x) (by omega)
      have he : y - x + x = y := by omega
      rw [he] at hi
      have hb := r_subadd k (y - x) x
      rw [he] at hb
      exact Nat.le_trans (Nat.mul_le_mul_right x hb) (by
        rw [Nat.add_mul, Nat.mul_add]
        exact Nat.add_le_add_right hi _)

/-- Exact 2× density transfer inequality: for `0 < x ≤ y`, `r_k(y) / y ≤ 2 · r_k(x) / x`. -/
theorem r_density_transfer (k x y : Nat) (hx : 0 < x) (hxy : x ≤ y) :
    r k y * x ≤ 2 * r k x * y := by
  refine Nat.le_trans (r_blocks k x y hx) ?_
  calc
    r k x * (y + x) ≤ r k x * (2 * y) := Nat.mul_le_mul_left _ (by omega)
    _ = 2 * r k x * y := by rw [← Nat.mul_assoc, Nat.mul_comm (r k x) 2]

/-- Integer `s`-th root `iroot s n` (largest `m` with `m^s ≤ n`, constructive via binary/linear search
    or simple fuel recursion, zero `Classical.choice`). -/
def irootAux (s n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | fuel + 1, lo => if (lo + 1) ^ s ≤ n then irootAux s n fuel (lo + 1) else lo

theorem irootAux_spec (s n : Nat) :
    ∀ fuel lo, lo ^ s ≤ n →
      (irootAux s n fuel lo) ^ s ≤ n ∧
      (n < (lo + fuel + 1) ^ s → n < (irootAux s n fuel lo + 1) ^ s)
  | 0, lo, hlo => ⟨hlo, fun hlt => hlt⟩
  | fuel + 1, lo, hlo => by
    unfold irootAux
    by_cases h : (lo + 1) ^ s ≤ n
    · simp only [h, ↓reduceIte]
      have ⟨h1, h2⟩ := irootAux_spec s n fuel (lo + 1) h
      refine ⟨h1, fun hlt => h2 ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 fuel] using hlt
    · simp only [h, ↓reduceIte]
      exact ⟨hlo, fun _ => Nat.lt_of_not_ge h⟩

/-- Exact integer `s`-th root `⌊n^(1/s)⌋` for `s ≥ 1`. -/
def iroot (s n : Nat) : Nat := irootAux s n n 0

theorem iroot_pow_le {s : Nat} (hs : 1 ≤ s) (n : Nat) : (iroot s n) ^ s ≤ n := by
  have h0 : 0 ^ s ≤ n := by
    have : 0 ^ s = 0 := Nat.zero_pow (by omega)
    omega
  exact (irootAux_spec s n n 0 h0).1

theorem lt_iroot_succ_pow {s : Nat} (hs : 1 ≤ s) (n : Nat) : n < (iroot s n + 1) ^ s := by
  have h0 : 0 ^ s ≤ n := by
    have : 0 ^ s = 0 := Nat.zero_pow (by omega)
    omega
  apply (irootAux_spec s n n 0 h0).2
  simp only [Nat.zero_add]
  have h1 : n + 1 ≤ (n + 1) ^ s := by
    calc
      n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ s := Nat.pow_le_pow_right (by omega) hs
  omega

/-- Constructive `Nat.log2` bounds: for `n ≥ 1`, `2^(Nat.log2 n) ≤ n < 2^(Nat.log2 n + 1)`. -/
theorem pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n :=
  (Nat.le_log2 (by omega)).mp (Nat.le_refl _)

theorem lt_pow_log2_succ {n : Nat} (hn : 1 ≤ n) : n < 2 ^ (Nat.log2 n + 1) :=
  Nat.lt_of_not_ge fun hle => by
    have hlog := (Nat.le_log2 (by omega)).mpr hle
    omega

end AdjacentErdos160
