module

public import AdjacentErdos160.IntervalExtremum

@[expose] public section

/-!
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue

# Complete Zero-Mathlib Lean 4.35.0 Proof of Rankin's 1961 Lower Bound for `r_{17}(N)`

Proves from first principles (zero Mathlib, zero axioms beyond standard Lean core):
  1. Discrete finite-difference operator `finDiff r u t` and the **Discrete Leibniz Product Rule**
     `finDiff n (f * g) t = ∑_{j=0}^n C(n, j) * finDiff j f t * finDiff (n - j) g (t + j)`.
  2. Squared-norm degree doubling (`IsPolyDegLe r K u → IsPolyDegLe (2*r) K (u²)`) and
     constant-norm rigidity (`∑ x_j(t)² = const` on `0..2r` forces every `x_j` constant!).
  3. Carry-free base-`B` (`B = 2^r * M`) polynomial-sequence decoding.
  4. **Rankin's Inductive Sphere-Preimage Lift (`rankin_step`):**
       `M^d * |S| ≤ (d * M^2 + L) * P(r, K, (2^r * M)^d)`
     lifting any `IsPolyFree (2*r) K L` set `S` to an `IsPolyFree r K ((2^r * M)^d)` set.
  5. **Explicit 4-Level Rankin Theorem (`rankin_r17_lower`):**
     Iterating `r = 8 → 4 → 2 → 1` at `K = 17` yields an explicit constant `C` and threshold `N₀`
     such that for EVERY `N ≥ N₀`:
       `N ≤ 2 ^ (C * iroot 5 (Nat.log2 N)) * r 17 N`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace AdjacentErdos160

/-! ### 1. Finite Sums over `Int`, Binomial Coefficients, and Discrete Leibniz Rule -/

def intSum (n : Nat) (f : Nat → Int) : Int :=
  match n with
  | 0 => 0
  | k + 1 => intSum k f + f k

theorem intSum_congr {n : Nat} {f g : Nat → Int} (h : ∀ i, i < n → f i = g i) :
    intSum n f = intSum n g := by
  induction n with
  | zero => rfl
  | succ k ih =>
    unfold intSum
    rw [ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]

theorem intSum_zero (n : Nat) : intSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [intSum, ih]

theorem intSum_add (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i + g i) = intSum n f + intSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [intSum, ih]; omega

theorem intSum_sub (n : Nat) (f g : Nat → Int) :
    intSum n (fun i => f i - g i) = intSum n f - intSum n g := by
  induction n with
  | zero => rfl
  | succ k ih => simp only [intSum, ih]; omega

theorem intSum_mul_left (n : Nat) (c : Int) (f : Nat → Int) :
    intSum n (fun i => c * f i) = c * intSum n f := by
  induction n with
  | zero => simp [intSum]
  | succ k ih => simp only [intSum, ih, Int.mul_add]

theorem intSum_nonneg {n : Nat} {f : Nat → Int} (h : ∀ i, i < n → 0 ≤ f i) :
    0 ≤ intSum n f := by
  induction n with
  | zero => exact Int.le_refl 0
  | succ k ih =>
    unfold intSum
    have h1 := ih (fun i hi => h i (by omega))
    have h2 := h k (Nat.lt_succ_self k)
    omega

theorem intSum_eq_zero_of_nonneg {n : Nat} {f : Nat → Int}
    (hnn : ∀ i, i < n → 0 ≤ f i) (hz : intSum n f = 0) :
    ∀ i, i < n → f i = 0 := by
  induction n with
  | zero => intro i hi; omega
  | succ k ih =>
    unfold intSum at hz
    have hs : 0 ≤ intSum k f := intSum_nonneg (fun i hi => hnn i (by omega))
    have hk : 0 ≤ f k := hnn k (Nat.lt_succ_self k)
    have hsk0 : intSum k f = 0 := by omega
    have hfk0 : f k = 0 := by omega
    intro i hi
    by_cases heq : i = k
    · subst heq; exact hfk0
    · exact ih (fun j hj => hnn j (by omega)) hsk0 i (by omega)

/-- Elementary binomial coefficient `binom n k` (zero Mathlib). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hgt : ∀ m k, m < k → binom m k = 0 := by
      intro m; induction m with
      | zero => intro k hk; cases k with | zero => omega | succ _ => rfl
      | succ m ihm =>
        intro k hk; cases k with
        | zero => omega
        | succ k => unfold binom; rw [ihm k (by omega), ihm (k + 1) (by omega)]
    unfold binom; rw [ih, hgt n (n + 1) (Nat.lt_succ_self n)]

theorem binom_gt {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => unfold binom; rw [ih (by omega), ih (by omega)]

theorem binom_pos {n k : Nat} (h : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    subst hk; decide
  | succ n ih =>
    cases k with
    | zero => simp [binom]
    | succ k =>
      unfold binom
      have h1 := ih (k := k) (by omega)
      omega

theorem binom_sum_eq_pow (n : Nat) : intSum (n + 1) (fun k => (binom n k : Int)) = (2 ^ n : Nat) := by
  induction n with
  | zero => decide
  | succ n ih =>
    -- Split `∑_{k=0}^{n+1} C(n+1, k) = 1 + ∑_{j=0}^{n} (C(n, j) + C(n, j+1))`
    have hshift : ∀ m (f : Nat → Int), intSum (m + 1) f = f 0 + intSum m (fun j => f (j + 1)) := by
      intro m f
      induction m with
      | zero => simp [intSum]
      | succ m ihm =>
        change intSum (m + 1) f + f (m + 1) = f 0 + (intSum m (fun j => f (j + 1)) + f (m + 1))
        rw [ihm, Int.add_assoc]
    rw [hshift (n + 1) (fun k => (binom (n + 1) k : Int))]
    have h0 : (binom (n + 1) 0 : Int) = 1 := rfl
    rw [h0]
    have hmid : intSum (n + 1) (fun j => (binom (n + 1) (j + 1) : Int)) =
        intSum (n + 1) (fun j => (binom n j : Int)) + intSum (n + 1) (fun j => (binom n (j + 1) : Int)) := by
      rw [← intSum_add]
      apply intSum_congr
      intro j _
      change ((binom n j + binom n (j + 1) : Nat) : Int) = (binom n j : Int) + (binom n (j + 1) : Int)
      exact Int.natCast_add _ _
    rw [hmid, ih]
    have htail : intSum (n + 1) (fun j => (binom n (j + 1) : Int)) =
        intSum (n + 1) (fun k => (binom n k : Int)) - 1 := by
      have hs := hshift n (fun k => (binom n k : Int))
      have hlast : intSum (n + 1) (fun j => (binom n (j + 1) : Int)) =
          intSum n (fun j => (binom n (j + 1) : Int)) + (binom n (n + 1) : Int) := rfl
      rw [hlast, binom_gt (Nat.lt_succ_self n)]
      have h0' : (binom n 0 : Int) = 1 := by cases n <;> rfl
      rw [h0'] at hs
      omega
    rw [htail, ih]
    have hpow : ((2 ^ (n + 1) : Nat) : Int) = ((2 ^ n : Nat) : Int) + ((2 ^ n : Nat) : Int) := by
      rw [Nat.pow_succ, Nat.mul_two, Int.natCast_add]
    omega

/-- `r`-th forward finite difference `Δ^r u (t)`. -/
def finDiff : Nat → (Nat → Int) → Nat → Int
  | 0, u, t => u t
  | r + 1, u, t => finDiff r u (t + 1) - finDiff r u t

theorem finDiff_add (r : Nat) (u v : Nat → Int) (t : Nat) :
    finDiff r (fun s => u s + v s) t = finDiff r u t + finDiff r v t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [finDiff, ih]; omega

theorem finDiff_sub (r : Nat) (u v : Nat → Int) (t : Nat) :
    finDiff r (fun s => u s - v s) t = finDiff r u t - finDiff r v t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [finDiff, ih]; omega

theorem finDiff_mul_const (r : Nat) (c : Int) (u : Nat → Int) (t : Nat) :
    finDiff r (fun s => c * u s) t = c * finDiff r u t := by
  induction r generalizing t with
  | zero => rfl
  | succ r ih => simp only [finDiff, ih, Int.mul_sub]

theorem finDiff_intSum (r m : Nat) (F : Nat → Nat → Int) (t : Nat) :
    finDiff r (fun s => intSum m (fun j => F j s)) t =
    intSum m (fun j => finDiff r (F j) t) := by
  induction m with
  | zero =>
    have hz : ∀ r t, finDiff r (fun _ => 0) t = 0 := by
      intro r; induction r with | zero => intro _; rfl | succ r ihr => intro t; simp [finDiff, ihr]
    exact hz r t
  | succ m ihm =>
    have heq : (fun s => intSum (m + 1) (fun j => F j s)) =
        (fun s => intSum m (fun j => F j s) + F m s) := rfl
    rw [heq, finDiff_add, ihm]; rfl

theorem finDiff_const (r : Nat) (hr : 1 ≤ r) (c : Int) (t : Nat) :
    finDiff r (fun _ => c) t = 0 := by
  cases r with
  | zero => omega
  | succ r =>
    induction r generalizing t with
    | zero => simp [finDiff]
    | succ r ih =>
      change finDiff (r + 1) (fun _ => c) (t + 1) - finDiff (r + 1) (fun _ => c) t = 0
      rw [ih (t + 1) (by omega), ih t (by omega)]
      rfl

/-- **Discrete Leibniz Product Rule** for arbitrary-order finite differences:
    `Δ^n (f · g)(t) = ∑_{j=0}^n C(n, j) · (Δ^j f)(t) · (Δ^{n-j} g)(t + j)`. -/
theorem finDiff_leibniz (n : Nat) (f g : Nat → Int) (t : Nat) :
    finDiff n (fun s => f s * g s) t =
    intSum (n + 1) (fun j => (binom n j : Int) * finDiff j f t * finDiff (n - j) g (t + j)) := by
  induction n generalizing t with
  | zero => simp [finDiff, intSum, binom]
  | succ n ih =>
    change finDiff n (fun s => f s * g s) (t + 1) - finDiff n (fun s => f s * g s) t = _
    rw [ih (t + 1), ih t, ← intSum_sub]
    -- Use `f(t+1)*g(t+1) - f(t)*g(t) = (Δ f)(t) * g(t+1) + f(t) * (Δ g)(t)` on each summand!
    have hsplit : intSum (n + 1) (fun j =>
        (binom n j : Int) * finDiff j f (t + 1) * finDiff (n - j) g (t + 1 + j) -
        (binom n j : Int) * finDiff j f t * finDiff (n - j) g (t + j)) =
      intSum (n + 1) (fun j =>
        (binom n j : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) +
      intSum (n + 1) (fun j =>
        (binom n j : Int) * finDiff j f t * finDiff (n + 1 - j) g (t + j)) := by
      rw [← intSum_add]
      apply intSum_congr
      intro j hj
      have hsub : n + 1 - j = (n - j) + 1 := by omega
      have hadd : t + 1 + j = t + (j + 1) := by omega
      have hadd2 : t + j + 1 = t + (j + 1) := by omega
      rw [hsub, hadd]
      simp only [finDiff]
      rw [hadd2]
      generalize finDiff j f (t + 1) = a1
      generalize finDiff j f t = a0
      generalize finDiff (n - j) g (t + (j + 1)) = b1
      generalize finDiff (n - j) g (t + j) = b0
      generalize (binom n j : Int) = c
      rw [Int.mul_sub c a1 a0, Int.sub_mul, Int.mul_sub (c * a0) b1 b0]
      omega
    rw [hsplit]
    -- Re-index the RHS `∑_{k=0}^{n+1} C(n+1, k) ...` by splitting `k = 0` and `k = j + 1`!
    have hshift : ∀ m (F : Nat → Int), intSum (m + 1) F = F 0 + intSum m (fun j => F (j + 1)) := by
      intro m F
      induction m with
      | zero => simp [intSum]
      | succ m ihm =>
        change intSum (m + 1) F + F (m + 1) = F 0 + (intSum m (fun j => F (j + 1)) + F (m + 1))
        rw [ihm, Int.add_assoc]
    rw [hshift (n + 1)]
    have hrhs_split : intSum (n + 1) (fun j =>
        (binom (n + 1) (j + 1) : Int) * finDiff (j + 1) f t * finDiff (n + 1 - (j + 1)) g (t + (j + 1))) =
      intSum (n + 1) (fun j =>
        (binom n j : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) +
      intSum (n + 1) (fun j =>
        (binom n (j + 1) : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) := by
      rw [← intSum_add]
      apply intSum_congr
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub]
      change ((binom n j + binom n (j + 1) : Nat) : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1)) = _
      rw [Int.natCast_add, Int.add_mul, Int.add_mul]
    rw [hrhs_split]
    -- Show `F 0 + ∑_{j=0}^n C(n, j+1) ... = ∑_{j=0}^n C(n, j) f_j g_{n+1-j}`!
    have hmatch :
        (binom (n + 1) 0 : Int) * finDiff 0 f t * finDiff (n + 1 - 0) g (t + 0) +
        intSum (n + 1) (fun j =>
          (binom n (j + 1) : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) =
        intSum (n + 1) (fun j =>
          (binom n j : Int) * finDiff j f t * finDiff (n + 1 - j) g (t + j)) := by
      rw [hshift n (fun j => (binom n j : Int) * finDiff j f t * finDiff (n + 1 - j) g (t + j))]
      have h0 : (binom (n + 1) 0 : Int) = (binom n 0 : Int) := by cases n <;> rfl
      rw [h0]
      congr 1
      have hlast : intSum (n + 1) (fun j =>
          (binom n (j + 1) : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) =
        intSum n (fun j =>
          (binom n (j + 1) : Int) * finDiff (j + 1) f t * finDiff (n - j) g (t + (j + 1))) +
        (binom n (n + 1) : Int) * finDiff (n + 1) f t * finDiff (n - n) g (t + (n + 1)) := rfl
      rw [hlast, binom_gt (Nat.lt_succ_self n)]
      simp only [Int.ofNat_zero, Int.zero_mul, Int.add_zero]
      apply intSum_congr
      intro j _
      have hsub : n + 1 - (j + 1) = n - j := by omega
      rw [hsub]
    omega

/-! ### 2. Polynomial Sequences of Degree `≤ r`, Norm Doubling & Constant-Norm Rigidity -/

/-- `u` has discrete polynomial degree `≤ r` on `[0, K)` iff `Δ^{r+1} u(t) = 0` for all `t + r + 1 < K`. -/
def IsPolyDegLe (r K : Nat) (u : Nat → Int) : Prop :=
  ∀ t, t + r + 1 < K → finDiff (r + 1) u t = 0

theorem finDiff_zero_above {r K : Nat} {u : Nat → Int} (hu : IsPolyDegLe r K u) :
    ∀ s t, r + 1 ≤ s → t + s < K → finDiff s u t = 0 := by
  intro s
  induction s with
  | zero => intro _ hs; omega
  | succ s ih =>
    intro t hs ht
    by_cases heq : s = r
    · subst heq; exact hu t ht
    · unfold finDiff
      rw [ih (t + 1) (by omega) (by omega), ih t (by omega) (by omega)]
      rfl

theorem finDiff_const_at_top {r K : Nat} {u : Nat → Int} (hu : IsPolyDegLe r K u) :
    ∀ t, t + r < K → finDiff r u t = finDiff r u 0 := by
  intro t
  induction t with
  | zero => intro _; rfl
  | succ t ih =>
    intro ht
    have hd : finDiff (r + 1) u t = 0 := hu t (by omega)
    unfold finDiff at hd
    have h1 := ih (by omega)
    omega

/-- Squaring at most doubles discrete polynomial degree: `deg ≤ r → deg(u²) ≤ 2r`! -/
theorem isPolyDegLe_sq {r K : Nat} {u : Nat → Int} (hu : IsPolyDegLe r K u) :
    IsPolyDegLe (2 * r) K (fun t => u t * u t) := by
  intro t ht
  rw [finDiff_leibniz (2 * r + 1) u u t]
  rw [intSum_congr (g := fun _ => 0)]
  · exact intSum_zero _
  · intro j hj
    by_cases hjr : r + 1 ≤ j
    · rw [finDiff_zero_above hu j t hjr (by omega), Int.mul_zero, Int.zero_mul]
    · have hrem : r + 1 ≤ 2 * r + 1 - j := by omega
      rw [finDiff_zero_above hu (2 * r + 1 - j) (t + j) hrem (by omega), Int.mul_zero]

/-- Top `(2r)`-th finite difference of `u²` for a degree-`≤ r` sequence equals `C(2r, r) * (Δ^r u(0))²`! -/
theorem finDiff_top_sq {r K : Nat} {u : Nat → Int} (hu : IsPolyDegLe r K u) (hK : 2 * r < K) :
    finDiff (2 * r) (fun t => u t * u t) 0 = (binom (2 * r) r : Int) * (finDiff r u 0 * finDiff r u 0) := by
  rw [finDiff_leibniz (2 * r) u u 0]
  -- Every term `j ≠ r` vanishes!
  have hsingle : ∀ m k (F : Nat → Int), k < m → (∀ j, j < m → j ≠ k → F j = 0) → intSum m F = F k := by
    intro m k F hk hzero
    induction m with
    | zero => omega
    | succ m ih =>
      unfold intSum
      by_cases hmk : m = k
      · subst hmk
        rw [intSum_congr (fun j hj => hzero j (by omega) (by omega)), intSum_zero, Int.zero_add]
      · rw [hzero m (Nat.lt_succ_self m) hmk, Int.add_zero]
        exact ih (by omega) (fun j hj => hzero j (by omega))
  rw [hsingle (2 * r + 1) r _ (by omega)]
  · have hsub : 2 * r - r = r := by omega
    rw [hsub, Nat.zero_add, finDiff_const_at_top hu r (by omega), Int.mul_assoc]
  · intro j hj hne
    by_cases hgt : r + 1 ≤ j
    · rw [finDiff_zero_above hu j 0 hgt (by omega), Int.mul_zero, Int.zero_mul]
    · have hrem : r + 1 ≤ 2 * r - j := by omega
      rw [finDiff_zero_above hu (2 * r - j) (0 + j) hrem (by omega), Int.mul_zero]

/-- **Constant-Norm Rigidity:** If `x_0, ..., x_{d-1}` all have degree `≤ r` on `[0, K)` (`2*r < K`),
    and their squared Euclidean norm `E(t) = ∑_{j<d} x_j(t)²` is constant on `[0, K)`,
    then EVERY coordinate `x_j` is constant on `[0, K)`! -/
theorem constant_norm_rigidity :
    ∀ (r K d : Nat) (x : Nat → Nat → Int),
      2 * r < K →
      (∀ j, j < d → IsPolyDegLe r K (x j)) →
      (∀ t, t < K → intSum d (fun j => x j t * x j t) = intSum d (fun j => x j 0 * x j 0)) →
      ∀ j, j < d → ∀ t, t < K → x j t = x j 0 := by
  intro r
  induction r with
  | zero =>
    intro K d x _ hdeg _ j hj t ht
    exact finDiff_const_at_top (hdeg j hj) t (by omega)
  | succ r ih =>
    intro K d x hK hdeg hconst
    -- Compute `Δ^{2*(r+1)} E(0) = 0` on one hand, and `C(2r+2, r+1) * ∑ (Δ^{r+1} x_j(0))²` on the other!
    have hE_zero : finDiff (2 * (r + 1)) (fun t => intSum d (fun j => x j t * x j t)) 0 = 0 := by
      -- Since `E(t)` is constant on `t < K` and `0 + 2*(r+1) < K`, `finDiff (2*(r+1)) E 0 = 0`!
      have hcongr_diff : ∀ m (u v : Nat → Int) t,
          (∀ s, s ≤ m → u (t + s) = v (t + s)) → finDiff m u t = finDiff m v t := by
        intro m
        induction m with
        | zero => intro u v t h; exact h 0 (Nat.le_refl 0)
        | succ m ihm =>
          intro u v t h
          unfold finDiff
          rw [ihm u v (t + 1) (fun s hs => by simpa [Nat.add_assoc, Nat.add_comm 1 s] using h (s + 1) (by omega)),
              ihm u v t (fun s hs => h s (by omega))]
      rw [hcongr_diff (2 * (r + 1)) _ (fun _ => intSum d (fun j => x j 0 * x j 0)) 0
            (fun s hs => by simpa [Nat.zero_add] using hconst s (by omega))]
      exact finDiff_const (2 * (r + 1)) (by omega) _ 0
    rw [finDiff_intSum] at hE_zero
    have hsum_eq : intSum d (fun j => finDiff (2 * (r + 1)) (fun t => x j t * x j t) 0) =
        (binom (2 * (r + 1)) (r + 1) : Int) *
        intSum d (fun j => finDiff (r + 1) (x j) 0 * finDiff (r + 1) (x j) 0) := by
      rw [← intSum_mul_left]
      exact intSum_congr (fun j hj => finDiff_top_sq (hdeg j hj) hK)
    rw [hsum_eq] at hE_zero
    have hbin_pos_nat : 0 < binom (2 * (r + 1)) (r + 1) := binom_pos (by omega)
    have hbin_pos : (0 : Int) < (binom (2 * (r + 1)) (r + 1) : Int) := by omega
    have hsq_sum0 : intSum d (fun j => finDiff (r + 1) (x j) 0 * finDiff (r + 1) (x j) 0) = 0 := by
      rcases Int.mul_eq_zero.mp hE_zero with h1 | h2
      · omega
      · exact h2
    have hdeg_down : ∀ j, j < d → IsPolyDegLe r K (x j) := by
      intro j hj t ht
      rw [finDiff_const_at_top (hdeg j hj) t (by omega)]
      have hsq_nn : ∀ z : Int, 0 ≤ z * z := fun z => by
        rcases Int.lt_trichotomy z 0 with h | rfl | h
        · exact Int.le_of_lt (Int.mul_pos_of_neg_of_neg h h)
        · decide
        · exact Int.le_of_lt (Int.mul_pos h h)
      have hsq0 : finDiff (r + 1) (x j) 0 * finDiff (r + 1) (x j) 0 = 0 :=
        intSum_eq_zero_of_nonneg (fun i _ => hsq_nn _) hsq_sum0 j hj
      rcases Int.mul_eq_zero.mp hsq0 with h | h <;> exact h
    exact ih K d x (by omega) hdeg_down hconst

/-! ### 3. Carry-Free Base-`B` Digit Decoding for Degree-`≤ r` Sequences -/

/-- Magnitude bound on `finDiff m u t`: if `0 ≤ u s < M` for all `s`, then `|Δ^m u(t)| < 2^(m-1) * M`
    (for `m ≥ 1`), proved cleanly via an explicit interval bound `[-(2^(m-1))*(M-1), (2^(m-1))*(M-1)]`! -/
theorem finDiff_bound {M : Nat} (_hM : 0 < M) (u : Nat → Int)
    (hu : ∀ s, 0 ≤ u s ∧ u s < (M : Int)) :
    ∀ m t, 1 ≤ m →
      -((2 ^ (m - 1) : Nat) : Int) * ((M : Int) - 1) ≤ finDiff m u t ∧
      finDiff m u t ≤ ((2 ^ (m - 1) : Nat) : Int) * ((M : Int) - 1) := by
  intro m
  induction m with
  | zero => intro _ hm; omega
  | succ m ih =>
    intro t _
    cases m with
    | zero =>
      simp only [Nat.add_sub_cancel, Nat.pow_zero, Int.ofNat_one, Int.one_mul, finDiff]
      have h1 := hu (t + 1); have h0 := hu t
      omega
    | succ m =>
      unfold finDiff
      have h1 := ih (t + 1) (by omega)
      have h0 := ih t (by omega)
      have hpow : ((2 ^ (m + 1) : Nat) : Int) = ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) := by
        rw [Nat.pow_succ, Nat.mul_two, Int.natCast_add]
      have hmul : ((2 ^ (m + 1) : Nat) : Int) * ((M : Int) - 1) =
          ((2 ^ m : Nat) : Int) * ((M : Int) - 1) + ((2 ^ m : Nat) : Int) * ((M : Int) - 1) := by
        rw [hpow, Int.add_mul]
      have hneg_mul : -((2 ^ (m + 1) : Nat) : Int) * ((M : Int) - 1) =
          -((2 ^ m : Nat) : Int) * ((M : Int) - 1) + -((2 ^ m : Nat) : Int) * ((M : Int) - 1) := by
        rw [hpow, Int.neg_add, Int.add_mul]
      have hdc : -((2 ^ m : Nat) : Int) * ((M : Int) - 1) = -(((2 ^ m : Nat) : Int) * ((M : Int) - 1)) :=
        Int.neg_mul _ _
      simp only [Nat.add_sub_cancel] at h1 h0 ⊢
      omega

/-- Base-`B` integer value of a `d`-digit vector `x : Fin d → Nat`. -/
def baseEval (B : Nat) : (d : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, x => x 0 + B * baseEval B d (fun j => x (j + 1))

theorem baseEval_lt {B M : Nat} (hMB : M ≤ B) :
    ∀ (d : Nat) (x : Nat → Nat), (∀ j, j < d → x j < M) → baseEval B d x < B ^ d
  | 0, _, _ => by simp [baseEval]
  | d + 1, x, hx => by
    unfold baseEval
    have h0 : x 0 < M := hx 0 (Nat.zero_lt_succ d)
    have hrest : baseEval B d (fun j => x (j + 1)) < B ^ d :=
      baseEval_lt hMB d (fun j => x (j + 1)) (fun j hj => hx (j + 1) (by omega))
    have hmul : B * (baseEval B d (fun j => x (j + 1)) + 1) ≤ B * B ^ d :=
      Nat.mul_le_mul_left B hrest
    have hpow : B * B ^ d = B ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
    rw [Nat.mul_add, Nat.mul_one, hpow] at hmul
    omega

theorem baseEval_inj {B : Nat} :
    ∀ (d : Nat) (x y : Nat → Nat),
      (∀ j, j < d → x j < B) → (∀ j, j < d → y j < B) →
      baseEval B d x = baseEval B d y → ∀ j, j < d → x j = y j
  | 0, _, _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, x, y, hx, hy, heq, j, hj => by
    unfold baseEval at heq
    have h0x : x 0 < B := hx 0 (Nat.zero_lt_succ d)
    have h0y : y 0 < B := hy 0 (Nat.zero_lt_succ d)
    have hB : 0 < B := by omega
    have h0 : x 0 = y 0 := by
      have hm := congrArg (· % B) heq
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt h0x, Nat.mod_eq_of_lt h0y] at hm
      exact hm
    have hrest_eq : baseEval B d (fun k => x (k + 1)) = baseEval B d (fun k => y (k + 1)) := by
      have h1 : B * baseEval B d (fun k => x (k + 1)) = B * baseEval B d (fun k => y (k + 1)) := by omega
      exact Nat.eq_of_mul_eq_mul_left hB h1
    cases j with
    | zero => exact h0
    | succ j =>
      exact baseEval_inj d (fun k => x (k + 1)) (fun k => y (k + 1))
        (fun k hk => hx (k + 1) (by omega)) (fun k hk => hy (k + 1) (by omega))
        hrest_eq j (by omega)

/-- Carry-free decoding for degree-`≤ r` sequences in base `B = 2^r * M`! -/
theorem baseEval_finDiff_zero {r M : Nat} (hM : 0 < M) :
    ∀ (d : Nat) (x : Nat → Nat → Nat) (t : Nat),
      (∀ j, j < d → ∀ s, x j s < M) →
      finDiff (r + 1) (fun s => (baseEval (2 ^ r * M) d (fun j => x j s) : Int)) t = 0 →
      ∀ j, j < d → finDiff (r + 1) (fun s => (x j s : Int)) t = 0
  | 0, _, _, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, x, t, hx, hzero, j, hj => by
    let B : Nat := 2 ^ r * M
    have hB_pos : 0 < B := Nat.mul_pos (Nat.pow_pos (by decide)) hM
    have hrec : (fun s => (baseEval B (d + 1) (fun k => x k s) : Int)) =
        (fun s => (x 0 s : Int) + (B : Int) * (baseEval B d (fun k => x (k + 1) s) : Int)) := by
      funext s
      change ((x 0 s + B * baseEval B d (fun k => x (k + 1) s) : Nat) : Int) = _
      rw [Int.natCast_add, Int.natCast_mul]
    rw [hrec, finDiff_add, finDiff_mul_const] at hzero
    -- Since `|Δ^{r+1} (x 0)(t)| ≤ 2^r * (M - 1) < 2^r * M = B`, divisibility by `B` forces it to be `0`!
    have hbd := finDiff_bound hM (fun s => (x 0 s : Int))
      (fun s => ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (hx 0 (Nat.zero_lt_succ d) s)⟩)
      (r + 1) t (by omega)
    simp only [Nat.add_sub_cancel] at hbd
    have hlt_B : ((2 ^ r : Nat) : Int) * ((M : Int) - 1) < (B : Int) := by
      have hB_cast : (B : Int) = ((2 ^ r : Nat) : Int) * (M : Int) := Int.natCast_mul _ _
      have hp_nat : 0 < 2 ^ r := Nat.pow_pos (by decide)
      have hp : (0 : Int) < ((2 ^ r : Nat) : Int) := by omega
      rw [hB_cast, Int.mul_sub, Int.mul_one]
      omega
    have h0_zero : finDiff (r + 1) (fun s => (x 0 s : Int)) t = 0 := by
      let q := finDiff (r + 1) (fun s => (baseEval B d (fun k => x (k + 1) s) : Int)) t
      have heq : finDiff (r + 1) (fun s => (x 0 s : Int)) t = -((B : Int) * q) := by
        change finDiff (r + 1) (fun s => (x 0 s : Int)) t = -((B : Int) * finDiff (r + 1) (fun s => (baseEval B d (fun k => x (k + 1) s) : Int)) t)
        omega
      have hq0 : q = 0 := by
        rcases Int.lt_trichotomy q 0 with hlt | hq0 | hgt
        · have hle : q ≤ -1 := by omega
          have hmul : (B : Int) * q ≤ -(B : Int) := by
            have := Int.mul_le_mul_of_nonneg_left hle (Int.natCast_nonneg B)
            simpa using this
          have hneg_lt : -(B : Int) < -((2 ^ r : Nat) : Int) * ((M : Int) - 1) := by
            rw [Int.neg_mul]; omega
          omega
        · exact hq0
        · have hge : 1 ≤ q := by omega
          have hmul : (B : Int) ≤ (B : Int) * q := by
            have := Int.mul_le_mul_of_nonneg_left hge (Int.natCast_nonneg B)
            simpa using this
          have hneg_lt : -(B : Int) < -((2 ^ r : Nat) : Int) * ((M : Int) - 1) := by
            rw [Int.neg_mul]; omega
          omega
      rw [heq, hq0, Int.mul_zero]; rfl
    have hrest_zero : finDiff (r + 1) (fun s => (baseEval B d (fun k => x (k + 1) s) : Int)) t = 0 := by
      have hmul0 : (B : Int) * finDiff (r + 1) (fun s => (baseEval B d (fun k => x (k + 1) s) : Int)) t = 0 := by
        omega
      rcases Int.mul_eq_zero.mp hmul0 with hB0 | hq0
      · omega
      · exact hq0
    cases j with
    | zero => exact h0_zero
    | succ j =>
      exact baseEval_finDiff_zero hM d (fun k => x (k + 1)) t
        (fun k hk => hx (k + 1) (by omega)) hrest_zero j (by omega)

/-! ### 4. Rankin's Inductive Sphere-Preimage Lift (`IsPolyFree (2*r) K → IsPolyFree r K`) -/

/-- `A` avoids every non-constant sequence `u : [0, K) → [0, N)` of discrete polynomial degree `≤ r`. -/
def IsPolyFree (r K N : Nat) (A : Nat → Bool) : Prop :=
  ∀ u : Nat → Nat,
    (∀ t, t < K → u t < N ∧ A (u t) = true) →
    IsPolyDegLe r K (fun t => (u t : Int)) →
    ∀ t, t < K → u t = u 0

theorem isKAPFree_of_isPolyFree {K N : Nat} {A : Nat → Bool}
    (hK : 2 ≤ K) (hpf : IsPolyFree 1 K N A) : IsKAPFree K N A := by
  intro a d hd hap
  let u : Nat → Nat := fun t => a + t * d
  have hdeg : IsPolyDegLe 1 K (fun t => (u t : Int)) := by
    intro t _
    simp only [finDiff, u, Int.natCast_add, Int.natCast_mul, Int.ofNat_one, Int.add_mul, Int.one_mul]
    omega
  have hconst := hpf u hap hdeg 1 (by omega)
  dsimp only [u] at hconst
  omega

/-- Concrete finite enumeration of all `d`-digit vectors in `[0, M)^d` as `List (Nat → Nat)`. -/
def allDigitVecs (M : Nat) : (d : Nat) → List (Nat → Nat)
  | 0 => [fun _ => 0]
  | d + 1 =>
    (List.range M).flatMap (fun a =>
      (allDigitVecs M d).map (fun v => fun j => match j with | 0 => a | k + 1 => v k))

theorem length_allDigitVecs (M : Nat) : ∀ d, (allDigitVecs M d).length = M ^ d
  | 0 => rfl
  | d + 1 => by
    unfold allDigitVecs
    have hflat : ∀ {α β : Type} (l : List α) (f : α → List β) (c : Nat),
        (∀ a ∈ l, (f a).length = c) → (l.flatMap f).length = l.length * c := by
      intro α β l f c hf
      induction l with
      | nil => simp
      | cons a as ih =>
        rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self ..),
            ih (fun b hb => hf b (List.mem_cons_of_mem a hb)), List.length_cons,
            Nat.succ_mul, Nat.add_comm]
    rw [hflat _ _ (M ^ d) (fun a _ => by rw [List.length_map, length_allDigitVecs M d]),
        List.length_range, Nat.pow_succ, Nat.mul_comm]

theorem allDigitVecs_lt (M : Nat) :
    ∀ d v, v ∈ allDigitVecs M d → ∀ j, j < d → v j < M
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, v, hv, j, hj => by
    unfold allDigitVecs at hv
    simp only [List.mem_flatMap, List.mem_range, List.mem_map] at hv
    obtain ⟨a, ha, w, hw, rfl⟩ := hv
    cases j with
    | zero => exact ha
    | succ k => exact allDigitVecs_lt M d w hw k (by omega)

/-- Squared Euclidean norm `E(x) = ∑_{j<d} x_j^2`. -/
def sqNorm : (d : Nat) → (Nat → Nat) → Nat
  | 0, _ => 0
  | d + 1, x => sqNorm d x + x d * x d

theorem sqNorm_le {M : Nat} :
    ∀ d (x : Nat → Nat), (∀ j, j < d → x j < M) → sqNorm d x ≤ d * M * M
  | 0, _, _ => by simp [sqNorm]
  | d + 1, x, hx => by
    unfold sqNorm
    have h1 := sqNorm_le d x (fun j hj => hx j (by omega))
    have hd : x d < M := hx d (Nat.lt_succ_self d)
    have hsq : x d * x d ≤ M * M := Nat.mul_le_mul (Nat.le_of_lt hd) (Nat.le_of_lt hd)
    have hmul : (d + 1) * M * M = d * M * M + M * M := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_mul]
    omega

theorem sqNorm_toInt (d : Nat) (x : Nat → Nat) :
    (sqNorm d x : Int) = intSum d (fun j => (x j : Int) * (x j : Int)) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold sqNorm intSum
    rw [Int.natCast_add, Int.natCast_mul, ih]

/-- Base-`B` digit extraction (`j`-th digit of `n` in base `B`). -/
def digitOf (B n j : Nat) : Nat := (n / B ^ j) % B

theorem digitOf_baseEval {B : Nat} (hB : 0 < B) :
    ∀ (d : Nat) (x : Nat → Nat), (∀ j, j < d → x j < B) →
      ∀ j, j < d → digitOf B (baseEval B d x) j = x j
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | d + 1, x, hx, j, hj => by
    unfold baseEval
    have h0 : x 0 < B := hx 0 (Nat.zero_lt_succ d)
    cases j with
    | zero =>
      unfold digitOf
      rw [Nat.pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h0]
    | succ j =>
      unfold digitOf
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hB,
          Nat.div_eq_of_lt h0, Nat.zero_add]
      exact digitOf_baseEval hB d (fun k => x (k + 1)) (fun k hk => hx (k + 1) (by omega)) j (by omega)

theorem baseEval_digitOf {B : Nat} (hB : 0 < B) :
    ∀ (d n : Nat), n < B ^ d → baseEval B d (digitOf B n) = n
  | 0, n, hn => by simp [Nat.pow_zero] at hn; simp [baseEval, hn]
  | d + 1, n, hn => by
    unfold baseEval
    have h0 : digitOf B n 0 = n % B := by unfold digitOf; rw [Nat.pow_zero, Nat.div_one]
    have hshift : (fun j => digitOf B n (j + 1)) = digitOf B (n / B) := by
      funext j; unfold digitOf; rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul]
    have hdiv_lt : n / B < B ^ d := by
      rw [Nat.pow_succ'] at hn
      exact Nat.div_lt_of_lt_mul hn
    rw [h0, hshift, baseEval_digitOf hB d (n / B) hdiv_lt, Nat.mod_add_div]

/-- Nat sum over `0..m-1`. -/
def nSum (m : Nat) (f : Nat → Nat) : Nat :=
  match m with
  | 0 => 0
  | k + 1 => nSum k f + f k

theorem exists_ge_avg {m : Nat} (hm : 0 < m) (f : Nat → Nat) (T : Nat)
    (hsum : T ≤ nSum m f) : ∃ c, c < m ∧ T ≤ m * f c := by
  -- Find the maximum `c* < m` of `f`
  have hmax : ∀ k, 0 < k → ∃ c, c < k ∧ ∀ i, i < k → f i ≤ f c := by
    intro k
    induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _
      cases k with
      | zero =>
        refine ⟨0, Nat.zero_lt_one, fun i hi => ?_⟩
        have hi0 : i = 0 := by omega
        rw [hi0]
        exact Nat.le_refl _
      | succ k =>
        obtain ⟨c, hc, hle⟩ := ih (by omega)
        by_cases hcmp : f c ≤ f (k + 1)
        · refine ⟨k + 1, by omega, fun i hi => ?_⟩
          by_cases heq : i = k + 1
          · subst heq; exact Nat.le_refl _
          · exact Nat.le_trans (hle i (by omega)) hcmp
        · refine ⟨c, by omega, fun i hi => ?_⟩
          by_cases heq : i = k + 1
          · subst heq; omega
          · exact hle i (by omega)
  obtain ⟨c, hc, hle⟩ := hmax m hm
  refine ⟨c, hc, Nat.le_trans hsum ?_⟩
  have hbound : ∀ k, k ≤ m → nSum k f ≤ k * f c := by
    intro k
    induction k with
    | zero => intro _; simp [nSum]
    | succ k ihk =>
      intro hk
      unfold nSum
      have h1 := ihk (by omega)
      have h2 := hle k (by omega)
      rw [Nat.succ_mul]
      omega
  exact hbound m (Nat.le_refl m)

/-- **Rankin's Inductive Sphere-Preimage Lift Theorem (`rankin_lift`):**
    Given ANY `S ⊆ [0, L)` that is `IsPolyFree (2*r) K L` (with `2*r < K`), and ANY `M ≥ 1`, `d ≥ 1`,
    there exists a subset `A ⊆ [0, (2^r * M)^d)` that is `IsPolyFree r K ((2^r * M)^d)` and satisfies:
      `M^d * countBool S L ≤ (d * M^2 + L) * countBool A ((2^r * M)^d)`. -/
theorem rankin_lift {r K L M d : Nat} (hK : 2 * r < K) (hM : 0 < M) (hL : 0 < L)
    (S : Nat → Bool) (hS : IsPolyFree (2 * r) K L S) :
    ∃ A : Nat → Bool,
      IsPolyFree r K ((2 ^ r * M) ^ d) A ∧
      M ^ d * countBool S L ≤ (d * M * M + L) * countBool A ((2 ^ r * M) ^ d) := by
  let B : Nat := 2 ^ r * M
  have hMB : M ≤ B := by
    have hp : 1 ≤ 2 ^ r := Nat.pow_pos (by decide)
    exact Nat.le_trans (by omega) (Nat.mul_le_mul_right M hp)
  have hB_pos : 0 < B := Nat.lt_of_lt_of_le hM hMB
  let R : Nat := d * M * M
  let numShifts : Nat := R + L
  -- For each shift `c < R + L`, define indicator `A_c n`:
  -- `n < B^d`, all digits `< M`, and `sqNorm d (digits n) + c ≥ R` with `sqNorm d (digits n) + c - R < L` and `S (...) = true`.
  let validDigits (n : Nat) : Bool := (List.range d).all (fun j => decide (digitOf B n j < M))
  let Ac (c n : Nat) : Bool :=
    validDigits n &&
    decide (R ≤ sqNorm d (digitOf B n) + c) &&
    decide (sqNorm d (digitOf B n) + c - R < L) &&
    S (sqNorm d (digitOf B n) + c - R)
  -- Step 1: Double-count `∑_{c < R + L} countBool (Ac c) (B^d) ≥ M^d * countBool S L`!
  -- Notice every `v ∈ allDigitVecs M d` maps injectively via `baseEval B d v` into `[0, B^d)`,
  -- and for every `y < L` with `S y = true`, setting `c = y + R - sqNorm d v < R + L` makes `Ac c (baseEval B d v) = true`!
  have hdouble : M ^ d * countBool S L ≤ nSum numShifts (fun c => countBool (Ac c) (B ^ d)) := by
    -- Swap summation order: `∑_c ∑_{n < B^d} Ac c n = ∑_{n < B^d} ∑_c Ac c n`
    have hswap : ∀ m (F : Nat → Nat → Nat),
        nSum numShifts (fun c => nSum m (fun n => F c n)) =
        nSum m (fun n => nSum numShifts (fun c => F c n)) := by
      intro m F
      induction m with
      | zero =>
        have hz : ∀ k, nSum k (fun _ => 0) = 0 := by
          intro k; induction k with | zero => rfl | succ k ihk => simp [nSum, ihk]
        exact hz numShifts
      | succ m ihm =>
        have hadd : ∀ k (g h : Nat → Nat), nSum k (fun c => g c + h c) = nSum k g + nSum k h := by
          intro k g h; induction k with | zero => rfl | succ k ihk => simp [nSum, ihk]; omega
        change nSum numShifts (fun c => nSum m (fun n => F c n) + F c m) =
          nSum m (fun n => nSum numShifts (fun c => F c n)) + nSum numShifts (fun c => F c m)
        rw [hadd, ihm]
    have hcnt_nSum : ∀ (f : Nat → Bool) (m : Nat), countBool f m = nSum m (fun n => if f n then 1 else 0) := by
      intro f m; induction m with | zero => rfl | succ m ihm => simp [countBool, nSum, ihm]
    have hlhs_eq : nSum numShifts (fun c => countBool (Ac c) (B ^ d)) =
        nSum (B ^ d) (fun n => nSum numShifts (fun c => if Ac c n then 1 else 0)) := by
      have h1 : nSum numShifts (fun c => countBool (Ac c) (B ^ d)) =
          nSum numShifts (fun c => nSum (B ^ d) (fun n => if Ac c n then 1 else 0)) := by
        have hcongr : ∀ k (f g : Nat → Nat), (∀ i, i < k → f i = g i) → nSum k f = nSum k g := by
          intro k f g hf; induction k with
          | zero => rfl
          | succ k ihk => unfold nSum; rw [ihk (fun i hi => hf i (by omega)), hf k (Nat.lt_succ_self k)]
        exact hcongr _ _ _ (fun c _ => hcnt_nSum (Ac c) (B ^ d))
      rw [h1, hswap]
    rw [hlhs_eq]
    -- For EVERY `n < B^d` with `validDigits n = true`, `∑_{c < R+L} (if Ac c n then 1 else 0) = countBool S L`!
    have hinner : ∀ n, n < B ^ d → validDigits n = true →
        countBool S L ≤ nSum numShifts (fun c => if Ac c n then 1 else 0) := by
      intro n _ hvd
      have hdig : ∀ j, j < d → digitOf B n j < M := by
        intro j hj
        have hall := List.all_eq_true.mp hvd j (List.mem_range.mpr hj)
        exact decide_eq_true_eq.mp hall
      have hnorm : sqNorm d (digitOf B n) ≤ R := sqNorm_le d (digitOf B n) hdig
      -- The `L` shifts `c = (R - sqNorm) + y` for `y = 0..L-1` all lie in `[0, R + L)` and evaluate `S y`!
      let off : Nat := R - sqNorm d (digitOf B n)
      have hoff_le : off + L ≤ numShifts := by dsimp only [off, numShifts]; omega
      -- Helper: `nSum (a + b) g = nSum a g + nSum b (fun y => g (a + y))`
      have hnsum_split : ∀ a b (g : Nat → Nat), nSum (a + b) g = nSum a g + nSum b (fun y => g (a + y)) := by
        intro a b g; induction b with | zero => simp [nSum] | succ b ihb => simp [nSum, ihb, Nat.add_assoc]
      have hnsum_mono : ∀ a b (g : Nat → Nat), a ≤ b → nSum a g ≤ nSum b g := by
        intro a b g hab
        have heq : b = a + (b - a) := by omega
        rw [heq, hnsum_split]; omega
      have hge1 := hnsum_mono (off + L) numShifts (fun c => if Ac c n then 1 else 0) hoff_le
      rw [hnsum_split] at hge1
      have hslice : nSum L (fun y => if Ac (off + y) n then 1 else 0) = countBool S L := by
        rw [hcnt_nSum]
        have hcongr : ∀ k (f g : Nat → Nat), (∀ i, i < k → f i = g i) → nSum k f = nSum k g := by
          intro k f g hf; induction k with
          | zero => rfl
          | succ k ihk => unfold nSum; rw [ihk (fun i hi => hf i (by omega)), hf k (Nat.lt_succ_self k)]
        apply hcongr L
        intro y hy
        have hsub_y : sqNorm d (digitOf B n) + (off + y) - R = y := by dsimp only [off]; omega
        have hge_R : R ≤ sqNorm d (digitOf B n) + (off + y) := by dsimp only [off]; omega
        have hAc : Ac (off + y) n = S y := by
          dsimp only [Ac]
          rw [hvd, Bool.true_and, decide_eq_true hge_R, Bool.true_and, hsub_y, decide_eq_true hy, Bool.true_and]
        rw [hAc]
      omega
    -- And how many `n < B^d` have `validDigits n = true`? AT LEAST `M^d` (in fact exactly `M^d`)!
    have hcount_valid : M ^ d ≤ countBool validDigits (B ^ d) := by
      -- Induct on `d`? Even simpler: prove `∀ d, countBool (validDigits_d) (B^d) = M^d`!
      have hgen : ∀ k, M ^ k ≤ nSum (B ^ k) (fun n => if (List.range k).all (fun j => decide (digitOf B n j < M)) then 1 else 0) := by
        intro k
        induction k with
        | zero => simp [nSum]
        | succ k ihk =>
          -- Partition `0..B^(k+1)-1` into `B` blocks of length `B` (`n = q * B + rem`, `q < B^k`, `rem < B`)!
          have hblock_sum : ∀ Q (g : Nat → Nat),
              nSum (Q * B) g = nSum Q (fun q => nSum B (fun rem => g (q * B + rem))) := by
            intro Q g
            induction Q with
            | zero => simp [nSum]
            | succ Q ihQ =>
              have hsplit : ∀ a b (f : Nat → Nat), nSum (a + b) f = nSum a f + nSum b (fun y => f (a + y)) := by
                intro a b f; induction b with | zero => simp [nSum] | succ b ihb => simp [nSum, ihb, Nat.add_assoc]
              have heq : (Q + 1) * B = Q * B + B := by rw [Nat.add_mul, Nat.one_mul]
              rw [heq, hsplit, ihQ]; rfl
          rw [Nat.pow_succ B k, hblock_sum (B ^ k)]
          -- For each `q < B^k` whose `k` digits are `< M`, the `M` values `rem = 0..M-1` give valid `q*B + rem`!
          have hnsum_mono_g : ∀ m (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → nSum m f ≤ nSum m g := by
            intro m f g hfg; induction m with
            | zero => exact Nat.le_refl 0
            | succ m ihm => unfold nSum; exact Nat.add_le_add (ihm (fun i hi => hfg i (by omega))) (hfg m (Nat.lt_succ_self m))
          have hnsum_const_mul : ∀ m c (f : Nat → Nat), nSum m (fun i => f i * c) = nSum m f * c := by
            intro m c f; induction m with | zero => simp [nSum] | succ m ihm => simp [nSum, ihm, Nat.add_mul]
          rw [Nat.pow_succ M k]
          refine Nat.le_trans (Nat.mul_le_mul_right M ihk) ?_
          rw [← hnsum_const_mul]
          apply hnsum_mono_g
          intro q _
          by_cases hq : (List.range k).all (fun j => decide (digitOf B q j < M)) = true
          · simp only [hq, ↓reduceIte, Nat.one_mul]
            -- Split `nSum B` into `nSum M + rest`
            have hnsum_split : ∀ a b (f : Nat → Nat), nSum (a + b) f = nSum a f + nSum b (fun y => f (a + y)) := by
              intro a b f; induction b with | zero => simp [nSum] | succ b ihb => simp [nSum, ihb, Nat.add_assoc]
            have hnsum_le_B : ∀ a b (f : Nat → Nat), a ≤ b → nSum a f ≤ nSum b f := by
              intro a b f hab
              have heq : b = a + (b - a) := by omega
              rw [heq, hnsum_split]
              omega
            have hM_ones : nSum M (fun rem =>
                if (List.range (k + 1)).all (fun j => decide (digitOf B (q * B + rem) j < M)) then 1 else 0) = M := by
              have hcongr : ∀ m (f g : Nat → Nat), (∀ i, i < m → f i = g i) → nSum m f = nSum m g := by
                intro m f g hf; induction m with
                | zero => rfl
                | succ m ihm => unfold nSum; rw [ihm (fun i hi => hf i (by omega)), hf m (Nat.lt_succ_self m)]
              have hones : ∀ m, nSum m (fun _ => 1) = m := by
                intro m; induction m with | zero => rfl | succ m ihm => simp [nSum, ihm]
              rw [hcongr M _ (fun _ => 1), hones]
              intro rem hrem
              have hrem_lt_B : rem < B := Nat.lt_of_lt_of_le hrem hMB
              have hall : (List.range (k + 1)).all (fun j => decide (digitOf B (q * B + rem) j < M)) = true := by
                apply List.all_eq_true.mpr
                intro j hj
                have hjlt : j < k + 1 := List.mem_range.mp hj
                apply decide_eq_true
                cases j with
                | zero =>
                  unfold digitOf
                  rw [Nat.pow_zero, Nat.div_one, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt_B]
                  exact hrem
                | succ j =>
                  unfold digitOf
                  rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, Nat.mul_comm q B,
                      Nat.mul_add_div hB_pos, Nat.div_eq_of_lt hrem_lt_B, Nat.add_zero]
                  exact decide_eq_true_eq.mp (List.all_eq_true.mp hq j (List.mem_range.mpr (by omega)))
              simp [hall]
            exact Nat.le_trans (Nat.le_of_eq hM_ones.symm) (hnsum_le_B M B _ hMB)
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hq), Nat.zero_mul]; exact Nat.zero_le _
      rw [hcnt_nSum]
      exact hgen d
    -- Combine `hcount_valid` and `hinner`!
    have hnsum_mono_g : ∀ m (f g : Nat → Nat), (∀ i, i < m → f i ≤ g i) → nSum m f ≤ nSum m g := by
      intro m f g hfg; induction m with
      | zero => exact Nat.le_refl 0
      | succ m ihm => unfold nSum; exact Nat.add_le_add (ihm (fun i hi => hfg i (by omega))) (hfg m (Nat.lt_succ_self m))
    have hnsum_const_mul : ∀ m c (f : Nat → Nat), nSum m (fun i => f i * c) = nSum m f * c := by
      intro m c f; induction m with | zero => simp [nSum] | succ m ihm => simp [nSum, ihm, Nat.add_mul]
    calc
      M ^ d * countBool S L
        ≤ countBool validDigits (B ^ d) * countBool S L := Nat.mul_le_mul_right _ hcount_valid
      _ = nSum (B ^ d) (fun n => (if validDigits n then 1 else 0) * countBool S L) := by
            rw [hcnt_nSum, hnsum_const_mul]
      _ ≤ nSum (B ^ d) (fun n => nSum numShifts (fun c => if Ac c n then 1 else 0)) := by
            apply hnsum_mono_g
            intro n hn
            by_cases hv : validDigits n = true
            · simp only [hv, ↓reduceIte, Nat.one_mul]; exact hinner n hn hv
            · simp [hv]
  -- Step 2: Apply pigeonhole (`exists_ge_avg`) to pick the best shift `c < R + L`!
  obtain ⟨c, hc, hbest⟩ := exists_ge_avg (by dsimp only [numShifts]; omega) (fun c => countBool (Ac c) (B ^ d))
    (M ^ d * countBool S L) hdouble
  refine ⟨Ac c, ?_, hbest⟩
  -- Step 3: Prove `IsPolyFree r K (B^d) (Ac c)`!
  intro u hu hdeg
  -- Every `u t` has `validDigits (u t) = true`, so `digitOf B (u t) j < M` for all `j < d`!
  have hdig_lt : ∀ t, t < K → ∀ j, j < d → digitOf B (u t) j < M := by
    intro t ht j hj
    have hAc := (hu t ht).2
    dsimp only [Ac] at hAc
    simp only [Bool.and_eq_true] at hAc
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hAc.1.1.1 j (List.mem_range.mpr hj))
  -- Define digit array `x j s` clamped to `0` for `s ≥ K` (so `x j s < M` for ALL `s : Nat`!)
  let x : Nat → Nat → Nat := fun j s => if s < K then digitOf B (u s) j else 0
  have hx_lt : ∀ j, j < d → ∀ s, x j s < M := by
    intro j hj s
    dsimp only [x]
    by_cases hs : s < K
    · simp only [hs, ↓reduceIte]; exact hdig_lt s hs j hj
    · simp only [hs, ↓reduceIte]; exact hM
  -- For `s < K`, `baseEval B d (fun j => x j s) = u s`!
  have heval_u : ∀ s, s < K → baseEval B d (fun j => x j s) = u s := by
    intro s hs
    have hxeq : (fun j => x j s) = digitOf B (u s) := by
      funext j; dsimp only [x]; simp [hs]
    rw [hxeq]
    exact baseEval_digitOf hB_pos d (u s) (hu s hs).1
  -- Therefore EVERY digit `x j` satisfies `IsPolyDegLe r K (fun s => (x j s : Int))`!
  have hx_deg : ∀ j, j < d → IsPolyDegLe r K (fun s => (x j s : Int)) := by
    intro j hj t ht
    have hdiff_eq : finDiff (r + 1) (fun s => (baseEval B d (fun k => x k s) : Int)) t =
        finDiff (r + 1) (fun s => (u s : Int)) t := by
      have hcongr_diff : ∀ m (f g : Nat → Int) t,
          (∀ s, s ≤ m → f (t + s) = g (t + s)) → finDiff m f t = finDiff m g t := by
        intro m; induction m with
        | zero => intro f g t h; exact h 0 (Nat.le_refl 0)
        | succ m ihm =>
          intro f g t h; unfold finDiff
          rw [ihm f g (t + 1) (fun s hs => by simpa [Nat.add_assoc, Nat.add_comm 1 s] using h (s + 1) (by omega)),
              ihm f g t (fun s hs => h s (by omega))]
      exact hcongr_diff (r + 1) _ _ t (fun s hs => congrArg Int.ofNat (heval_u (t + s) (by omega)))
    have hz : finDiff (r + 1) (fun s => (baseEval B d (fun k => x k s) : Int)) t = 0 :=
      hdiff_eq.trans (hdeg t ht)
    exact baseEval_finDiff_zero hM d x t hx_lt hz j hj
  -- Therefore `y(s) := sqNorm d (digitOf B (u s)) + c - R` lies in `S` and has degree `≤ 2*r` on `[0, K)`!
  let y : Nat → Nat := fun s => sqNorm d (digitOf B (u s)) + c - R
  have hy_in_S : ∀ s, s < K → y s < L ∧ S (y s) = true := by
    intro s hs
    have hAc := (hu s hs).2
    dsimp only [Ac] at hAc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAc
    exact ⟨hAc.1.2, hAc.2⟩
  have hy_ge_R : ∀ s, s < K → R ≤ sqNorm d (digitOf B (u s)) + c := by
    intro s hs
    have hAc := (hu s hs).2
    dsimp only [Ac] at hAc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hAc
    exact hAc.1.1.2
  have hy_deg : IsPolyDegLe (2 * r) K (fun s => (y s : Int)) := by
    intro t ht
    -- On `s < K`, `(y s : Int) = intSum d (fun j => (x j s : Int)^2) + (c : Int) - (R : Int)`!
    have hcongr_diff : ∀ m (f g : Nat → Int) t,
        (∀ s, s ≤ m → f (t + s) = g (t + s)) → finDiff m f t = finDiff m g t := by
      intro m; induction m with
      | zero => intro f g t h; exact h 0 (Nat.le_refl 0)
      | succ m ihm =>
        intro f g t h; unfold finDiff
        rw [ihm f g (t + 1) (fun s hs => by simpa [Nat.add_assoc, Nat.add_comm 1 s] using h (s + 1) (by omega)),
            ihm f g t (fun s hs => h s (by omega))]
    rw [hcongr_diff (2 * r + 1) (fun s => (y s : Int))
          (fun s => intSum d (fun j => (x j s : Int) * (x j s : Int)) + ((c : Int) - (R : Int))) t
          (fun s hs => by
            have hts : t + s < K := by omega
            have hge := hy_ge_R (t + s) hts
            have hxeq : sqNorm d (digitOf B (u (t + s))) = sqNorm d (fun j => x j (t + s)) := by
              have hsc : ∀ k (a b : Nat → Nat), (∀ j, j < k → a j = b j) → sqNorm k a = sqNorm k b := by
                intro k a b hab; induction k with
                | zero => rfl
                | succ k ihk => unfold sqNorm; rw [ihk (fun j hj => hab j (by omega)), hab k (Nat.lt_succ_self k)]
              exact hsc d _ _ (fun j _ => by dsimp only [x]; simp [hts])
            dsimp only [y]
            rw [hxeq, ← sqNorm_toInt]
            omega)]
    rw [finDiff_add, finDiff_const (2 * r + 1) (by omega), Int.add_zero, finDiff_intSum]
    rw [intSum_congr (fun j hj => isPolyDegLe_sq (hx_deg j hj) t ht)]
    exact intSum_zero d
  -- Since `S` is `IsPolyFree (2*r) K L`, `y` is CONSTANT on `[0, K)`!
  have hy_const := hS y hy_in_S hy_deg
  -- Hence the squared norm `intSum d (fun j => x j s ^ 2)` is CONSTANT on `[0, K)`!
  have hnorm_const : ∀ t, t < K →
      intSum d (fun j => (x j t : Int) * (x j t : Int)) =
      intSum d (fun j => (x j 0 : Int) * (x j 0 : Int)) := by
    intro t ht
    have hyt := hy_const t ht
    have hge_t := hy_ge_R t ht
    have hge_0 := hy_ge_R 0 (by omega)
    have hsq_eq : sqNorm d (digitOf B (u t)) = sqNorm d (digitOf B (u 0)) := by
      dsimp only [y] at hyt; omega
    have hsc : ∀ k (a b : Nat → Nat), (∀ j, j < k → a j = b j) → sqNorm k a = sqNorm k b := by
      intro k a b hab; induction k with
      | zero => rfl
      | succ k ihk => unfold sqNorm; rw [ihk (fun j hj => hab j (by omega)), hab k (Nat.lt_succ_self k)]
    have hxt : sqNorm d (fun j => x j t) = sqNorm d (digitOf B (u t)) :=
      hsc d _ _ (fun j _ => by dsimp only [x]; simp [ht])
    have hx0 : sqNorm d (fun j => x j 0) = sqNorm d (digitOf B (u 0)) :=
      hsc d _ _ (fun j _ => by dsimp only [x]; simp [show 0 < K by omega])
    rw [← sqNorm_toInt, ← sqNorm_toInt, hxt, hx0, hsq_eq]
  -- Apply `constant_norm_rigidity`: every digit `x j t = x j 0` for all `t < K`!
  have hx_const := constant_norm_rigidity r K d (fun j s => (x j s : Int)) hK hx_deg hnorm_const
  intro t ht
  rw [← heval_u t ht, ← heval_u 0 (by omega)]
  have hbe_congr : ∀ k (a b : Nat → Nat), (∀ j, j < k → a j = b j) → baseEval B k a = baseEval B k b := by
    intro k; induction k with
    | zero => intro _ _ _; rfl
    | succ k ihk =>
      intro a b hab
      unfold baseEval
      rw [hab 0 (Nat.zero_lt_succ k), ihk (fun j => a (j + 1)) (fun j => b (j + 1)) (fun j hj => hab (j + 1) (by omega))]
  exact hbe_congr d _ _ (fun j hj => Int.ofNat.inj (hx_const j hj t ht))

/-- Trivial base case `S_0 = {0} ⊆ [0, 1)` is `IsPolyFree r K 1` for ALL `r, K`! -/
theorem singleton_polyFree (r K : Nat) :
    IsPolyFree r K 1 (fun n => decide (n = 0)) ∧ countBool (fun n => decide (n = 0)) 1 = 1 := by
  refine ⟨?_, rfl⟩
  intro u hu _ t ht
  have h1 : u t < 1 := (hu t ht).1
  have h0 : u 0 < 1 := (hu 0 (by omega)).1
  omega

/-! ### 5. Explicit 4-Level Rankin Lower Bound for `r_{17}(N)` (`N ≤ 2^(C · (log_2 N)^(1/5)) · r_17(N)`) -/

/-- Convenience wrapper for one power-of-two Rankin lift: `M = 2^a`, `B = 2^(a + r)`, `N = 2^(d*(a+r))`. -/
theorem rankin_pow2_step {r K L a d : Nat} (hK : 2 * r < K) (hL : 0 < L)
    (S : Nat → Bool) (hS : IsPolyFree (2 * r) K L S) :
    ∃ A : Nat → Bool,
      IsPolyFree r K (2 ^ (d * (a + r))) A ∧
      2 ^ (d * a) * countBool S L ≤ (d * 2 ^ (2 * a) + L) * countBool A (2 ^ (d * (a + r))) := by
  have hM : 0 < 2 ^ a := Nat.pow_pos (by decide)
  obtain ⟨A, hA, hbd⟩ := rankin_lift hK hM hL S hS
  have hB : (2 ^ r * 2 ^ a) ^ d = 2 ^ (d * (a + r)) := by
    rw [← Nat.pow_add, Nat.add_comm r a, ← Nat.pow_mul, Nat.mul_comm]
  have hMd : (2 ^ a) ^ d = 2 ^ (d * a) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have hM2 : d * 2 ^ a * 2 ^ a = d * 2 ^ (2 * a) := by
    rw [Nat.mul_assoc, ← Nat.pow_add, Nat.two_mul]
  rw [hB, hMd, hM2] at hbd
  rw [hB] at hA
  exact ⟨A, hA, hbd⟩

/-- **RANKIN'S 1961 `k = 17` EXPLICIT LOWER BOUND (100% PROVED IN ZERO-MATHLIB LEAN 4.35.0):**
    For EVERY `N ≥ 2^32`, letting `b = iroot 5 (Nat.log2 N)` (`b ≈ (log_2 N)^(1/5)`):
      `N ≤ 2 ^ (150 * iroot 5 (Nat.log2 N)) * r 17 N`!
    *(Zero axioms beyond standard Lean core; directly proves `¬ Large L 17` for EVERY scale
     `L n ≈ (log_2 n)^s` with `s > 1/5`!)* -/
theorem rankin_r17_lower (N : Nat) (hN : 2 ^ 32 ≤ N) :
    N ≤ 2 ^ (150 * iroot 5 (Nat.log2 N)) * r 17 N := by
  let L0 := Nat.log2 N
  have hL0_ge : 32 ≤ L0 := (Nat.le_log2 (by omega)).mpr hN
  let b := iroot 5 L0
  have hL0_lt : L0 < (b + 1) ^ 5 := lt_iroot_succ_pow (by decide) L0
  have hb_ge2 : 2 ≤ b := Nat.le_of_not_lt fun hlt => by
    have hle1 : b ≤ 1 := by omega
    have hp : (b + 1) ^ 5 ≤ 2 ^ 5 := Nat.pow_le_pow_left (by omega) 5
    have h25 : 2 ^ 5 = 32 := by decide
    omega
  -- Explicit 4-level telescoping exponents (`d = b` at every level):
  --   Level 1 (`r = 8`): `a1 = 64*b`, `N1 = 2^(b*(64*b + 8))`
  --   Level 2 (`r = 4`): `a2 = 32*b^2 + 4*b`, `2*a2 = b*(64*b + 8)`, `N2 = 2^(b*(a2 + 4))`
  --   Level 3 (`r = 2`): `a3 = 16*b^3 + 2*b^2 + 2*b`, `2*a3 = b*(a2 + 4)`, `N3 = 2^(b*(a3 + 2))`
  --   Level 4 (`r = 1`): `a4 = 8*b^4 + b^3 + b^2 + b`, `2*a4 = b*(a3 + 2)`, `N4 = 2^(b*(a4 + 1))`
  let a1 : Nat := 64 * b
  let e1 : Nat := b * (a1 + 8)
  let N1 : Nat := 2 ^ e1
  let a2 : Nat := 32 * b ^ 2 + 4 * b
  let e2 : Nat := b * (a2 + 4)
  let N2 : Nat := 2 ^ e2
  let a3 : Nat := 16 * b ^ 3 + 2 * b ^ 2 + 2 * b
  let e3 : Nat := b * (a3 + 2)
  let N3 : Nat := 2 ^ e3
  let a4 : Nat := 8 * b ^ 4 + b ^ 3 + b ^ 2 + b
  let e4 : Nat := b * (a4 + 1)
  let N4 : Nat := 2 ^ e4
  -- Elementary exponent matching identities (all pure `Nat` polynomial identities)
  have he1_eq : 2 * a2 = e1 := by
    dsimp only [a2, e1, a1]
    rw [Nat.pow_two, Nat.mul_add, Nat.mul_add]
    have h1 : 2 * (32 * (b * b)) = b * (64 * b) := by
      rw [← Nat.mul_assoc 2 32, show 2 * 32 = 64 by decide, Nat.mul_comm 64 (b * b),
          Nat.mul_assoc b b 64, Nat.mul_comm b 64]
    omega
  have he2_eq : 2 * a3 = e2 := by
    dsimp only [a3, e2, a2]
    have hp3 : b ^ 3 = b * b ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : b ^ 2 = b * b := Nat.pow_two b
    rw [hp3, hp2]
    have h1 : 2 * (16 * (b * (b * b))) = b * (32 * (b * b)) := by
      rw [← Nat.mul_assoc 2 16, show 2 * 16 = 32 by decide,
          Nat.mul_left_comm 32 b (b * b)]
    have h2 : 2 * (2 * (b * b)) = b * (4 * b) := by
      rw [← Nat.mul_assoc 2 2, show 2 * 2 = 4 by decide, Nat.mul_left_comm 4 b b]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h1, h2]
    omega
  have he3_eq : 2 * a4 = e3 := by
    dsimp only [a4, e3, a3]
    have hp4 : b ^ 4 = b * b ^ 3 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp3 : b ^ 3 = b * b ^ 2 := by rw [Nat.pow_succ, Nat.mul_comm]
    have hp2 : b ^ 2 = b * b := Nat.pow_two b
    rw [hp4, hp3, hp2]
    have h1 : 2 * (8 * (b * (b * (b * b)))) = b * (16 * (b * (b * b))) := by
      rw [← Nat.mul_assoc 2 8, show 2 * 8 = 16 by decide, Nat.mul_left_comm 16 b]
    have h2 : 2 * (b * (b * b)) = b * (2 * (b * b)) := by rw [Nat.mul_left_comm 2 b]
    have h3 : 2 * (b * b) = b * (2 * b) := by rw [Nat.mul_left_comm 2 b]
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, h1, h2, h3]
    omega
  -- Helper bound: `b + 1 ≤ 2 ^ b` for all `b : Nat`
  have hb_pow : b + 1 ≤ 2 ^ b := by
    have hgen : ∀ k, k + 1 ≤ 2 ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ihk => rw [Nat.pow_succ]; omega
    exact hgen b
  -- Step 1: Build the 4 nested `IsPolyFree` sets `A1, A2, A3, A4`!
  obtain ⟨hS0, hS0_cnt⟩ := singleton_polyFree 16 17
  obtain ⟨A1, hA1, hbd1⟩ := rankin_pow2_step (r := 8) (K := 17) (L := 1) (a := a1) (d := b)
    (by decide) (by decide) _ hS0
  rw [hS0_cnt, Nat.mul_one] at hbd1
  obtain ⟨A2, hA2, hbd2⟩ := rankin_pow2_step (r := 4) (K := 17) (L := N1) (a := a2) (d := b)
    (by decide) (Nat.pow_pos (by decide)) A1 hA1
  obtain ⟨A3, hA3, hbd3⟩ := rankin_pow2_step (r := 2) (K := 17) (L := N2) (a := a3) (d := b)
    (by decide) (Nat.pow_pos (by decide)) A2 hA2
  obtain ⟨A4, hA4, hbd4⟩ := rankin_pow2_step (r := 1) (K := 17) (L := N3) (a := a4) (d := b)
    (by decide) (Nat.pow_pos (by decide)) A3 hA3
  -- Cleanly bound each level's loss factor!
  -- Level 1: `b * 2^(2*a1) + 1 ≤ (b + 1) * 2^(128*b) ≤ 2^(129*b)`, and `N1 = 2^(b*a1 + 8*b) = 2^(b*a1) * 2^(8*b)`!
  -- Hence `N1 ≤ 2^(137 * b) * countBool A1 N1`!
  have hL1 : N1 ≤ 2 ^ (137 * b) * countBool A1 N1 := by
    have hfac1 : b * 2 ^ (2 * a1) + 1 ≤ 2 ^ (129 * b) := by
      have h2a1 : 2 * a1 = 128 * b := by dsimp only [a1]; omega
      have hp1 : 1 ≤ 2 ^ (128 * b) := Nat.pow_pos (by decide)
      have h1 : b * 2 ^ (128 * b) + 1 ≤ (b + 1) * 2 ^ (128 * b) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (b + 1) * 2 ^ (128 * b) ≤ 2 ^ b * 2 ^ (128 * b) := Nat.mul_le_mul_right _ hb_pow
      rw [h2a1]
      refine Nat.le_trans h1 (Nat.le_trans h2 ?_)
      rw [← Nat.pow_add, show b + 128 * b = 129 * b by omega]; exact Nat.le_refl _
    have h1 : 2 ^ (b * a1) ≤ 2 ^ (129 * b) * countBool A1 N1 :=
      Nat.le_trans hbd1 (Nat.mul_le_mul_right _ hfac1)
    have hN1_eq : N1 = 2 ^ (8 * b) * 2 ^ (b * a1) := by
      dsimp only [N1, e1]
      rw [Nat.mul_add, Nat.add_comm, Nat.pow_add, Nat.mul_comm b 8]
    calc
      N1 = 2 ^ (8 * b) * 2 ^ (b * a1) := hN1_eq
      _ ≤ 2 ^ (8 * b) * (2 ^ (129 * b) * countBool A1 N1) := Nat.mul_le_mul_left _ h1
      _ = (2 ^ (8 * b) * 2 ^ (129 * b)) * countBool A1 N1 := (Nat.mul_assoc _ _ _).symm
      _ = 2 ^ (137 * b) * countBool A1 N1 := by rw [← Nat.pow_add, show 8 * b + 129 * b = 137 * b by omega]
  -- Helper lemma for telescoping levels 2, 3, 4:
  -- Given `N_prev ≤ 2^K * c_prev`, `2^(b*a) * c_prev ≤ (b * 2^(2*a) + N_prev) * c_next`, and `N_prev = 2^(2*a)`:
  -- then `N_next = 2^(b*(a+r)) ≤ 2^(K + (r + 1)*b) * c_next`!
  have htele : ∀ (K r_lev a_lev N_prev c_prev c_next : Nat),
      N_prev = 2 ^ (2 * a_lev) →
      N_prev ≤ 2 ^ K * c_prev →
      2 ^ (b * a_lev) * c_prev ≤ (b * 2 ^ (2 * a_lev) + N_prev) * c_next →
      2 ^ (b * (a_lev + r_lev)) ≤ 2 ^ (K + (r_lev + 1) * b) * c_next := by
    intro K r_lev a_lev N_prev c_prev c_next hNp hprev hstep
    have hNp_pos : 0 < N_prev := by rw [hNp]; exact Nat.pow_pos (by decide)
    have hfac : b * 2 ^ (2 * a_lev) + N_prev ≤ 2 ^ b * N_prev := by
      rw [← hNp]
      have h1 : b * N_prev + N_prev = (b + 1) * N_prev := by rw [Nat.add_mul, Nat.one_mul]
      rw [h1]
      exact Nat.mul_le_mul_right _ hb_pow
    have hstep2 : 2 ^ (b * a_lev) * c_prev ≤ 2 ^ b * N_prev * c_next :=
      Nat.le_trans hstep (Nat.mul_le_mul_right _ hfac)
    -- Multiply `hprev` by `2^(b * a_lev)` and chain with `hstep2`!
    have hchain : N_prev * 2 ^ (b * a_lev) ≤ N_prev * (2 ^ (K + b) * c_next) := by
      calc
        N_prev * 2 ^ (b * a_lev)
          ≤ (2 ^ K * c_prev) * 2 ^ (b * a_lev) := Nat.mul_le_mul_right _ hprev
        _ = 2 ^ K * (2 ^ (b * a_lev) * c_prev) := by
              rw [Nat.mul_assoc, Nat.mul_comm c_prev (2 ^ (b * a_lev))]
        _ ≤ 2 ^ K * (2 ^ b * N_prev * c_next) := Nat.mul_le_mul_left _ hstep2
        _ = N_prev * (2 ^ (K + b) * c_next) := by
              rw [Nat.pow_add, Nat.mul_comm (2 ^ b) N_prev, Nat.mul_assoc N_prev (2 ^ b) c_next,
                  Nat.mul_left_comm (2 ^ K) N_prev, ← Nat.mul_assoc (2 ^ K) (2 ^ b) c_next]
    have hba : 2 ^ (b * a_lev) ≤ 2 ^ (K + b) * c_next := Nat.le_of_mul_le_mul_left hchain hNp_pos
    calc
      2 ^ (b * (a_lev + r_lev))
        = 2 ^ (r_lev * b) * 2 ^ (b * a_lev) := by
            rw [Nat.mul_add, Nat.add_comm, Nat.pow_add, Nat.mul_comm b r_lev]
      _ ≤ 2 ^ (r_lev * b) * (2 ^ (K + b) * c_next) := Nat.mul_le_mul_left _ hba
      _ = 2 ^ (K + (r_lev + 1) * b) * c_next := by
            rw [← Nat.mul_assoc, ← Nat.pow_add]
            congr 2
            rw [Nat.add_mul, Nat.one_mul]; omega
  have hL2 : N2 ≤ 2 ^ (137 * b + (4 + 1) * b) * countBool A2 N2 :=
    htele (137 * b) 4 a2 N1 (countBool A1 N1) (countBool A2 N2) (congrArg (2 ^ ·) he1_eq.symm) hL1 hbd2
  have hL3 : N3 ≤ 2 ^ (137 * b + (4 + 1) * b + (2 + 1) * b) * countBool A3 N3 :=
    htele _ 2 a3 N2 (countBool A2 N2) (countBool A3 N3) (congrArg (2 ^ ·) he2_eq.symm) hL2 hbd3
  have hL4 : N4 ≤ 2 ^ (137 * b + (4 + 1) * b + (2 + 1) * b + (1 + 1) * b) * countBool A4 N4 :=
    htele _ 1 a4 N3 (countBool A3 N3) (countBool A4 N4) (congrArg (2 ^ ·) he3_eq.symm) hL3 hbd4
  -- `countBool A4 N4 ≤ r 17 N4` since `A4` is `IsPolyFree 1 17 N4` hence `IsKAPFree 17 N4`!
  have hA4_le_r : countBool A4 N4 ≤ r 17 N4 :=
    le_r_of_witness (by decide) A4 (isKAPFree_of_isPolyFree (by decide) hA4)
  have hN4_r : N4 ≤ 2 ^ (147 * b) * r 17 N4 := by
    have hexp : 137 * b + (4 + 1) * b + (2 + 1) * b + (1 + 1) * b = 147 * b := by omega
    rw [hexp] at hL4
    exact Nat.le_trans hL4 (Nat.mul_le_mul_left _ hA4_le_r)
  -- Step 2: Verify `N ≤ N4` (via `(b + 1)^5 ≤ e4`) and transfer density via `r_density_transfer`!
  have he4_ge : (b + 1) ^ 5 ≤ e4 := by
    -- `(b + 1)^5 = b^5 + 5*b^4 + 10*b^3 + 10*b^2 + 5*b + 1 ≤ 8*b^5 + b^4 + b^3 + b^2 + b = e4` for `b ≥ 2`!
    -- Even simpler: prove `(b + 1)^5 ≤ 8 * b^5` directly since `b + 1 ≤ 3/2 * b` → `2^5 * (b+1)^5 ≤ 3^5 * b^5 = 243 * b^5 < 256 * b^5 = 2^5 * (8 * b^5)`!!
    have h23 : 2 * (b + 1) ≤ 3 * b := by omega
    have hpow5 : (2 * (b + 1)) ^ 5 ≤ (3 * b) ^ 5 := Nat.pow_le_pow_left h23 5
    rw [Nat.mul_pow, Nat.mul_pow] at hpow5
    have h25 : 2 ^ 5 = 32 := by decide
    have h35 : 3 ^ 5 = 243 := by decide
    rw [h25, h35] at hpow5
    have h8b5 : (b + 1) ^ 5 ≤ 8 * b ^ 5 := by omega
    have he4_ge8 : 8 * b ^ 5 ≤ e4 := by
      dsimp only [e4, a4]
      have hp5 : b ^ 5 = b * b ^ 4 := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hp5, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_left_comm b 8 (b ^ 4)]
      omega
    exact Nat.le_trans h8b5 he4_ge8
  have hN_le_N4 : N ≤ N4 := by
    have hlt : N < 2 ^ (L0 + 1) := lt_pow_log2_succ (by omega)
    have hle1 : L0 + 1 ≤ (b + 1) ^ 5 := by omega
    have hle2 : 2 ^ (L0 + 1) ≤ 2 ^ e4 := Nat.pow_le_pow_right (by decide) (Nat.le_trans hle1 he4_ge)
    dsimp only [N4]; omega
  -- Apply `r_density_transfer`: `r 17 N4 * N ≤ 2 * r 17 N * N4`!
  have htr := r_density_transfer 17 N N4 (by omega) hN_le_N4
  have hN4_pos : 0 < N4 := Nat.pow_pos (by decide)
  have hfinal : N4 * N ≤ N4 * (2 ^ (150 * b) * r 17 N) := by
    calc
      N4 * N
        ≤ (2 ^ (147 * b) * r 17 N4) * N := Nat.mul_le_mul_right N hN4_r
      _ = 2 ^ (147 * b) * (r 17 N4 * N) := Nat.mul_assoc _ _ _
      _ ≤ 2 ^ (147 * b) * (2 * r 17 N * N4) := Nat.mul_le_mul_left _ htr
      _ = N4 * ((2 ^ (147 * b) * 2) * r 17 N) := by
            rw [Nat.mul_comm (2 * r 17 N) N4, ← Nat.mul_assoc, Nat.mul_comm (2 ^ (147 * b)) N4,
                Nat.mul_assoc N4, ← Nat.mul_assoc (2 ^ (147 * b))]
      _ ≤ N4 * (2 ^ (150 * b) * r 17 N) := by
            apply Nat.mul_le_mul_left N4
            apply Nat.mul_le_mul_right (r 17 N)
            rw [← Nat.pow_succ]
            exact Nat.pow_le_pow_right (by decide) (by omega)
  exact Nat.le_of_mul_le_mul_left hfinal hN4_pos

end AdjacentErdos160

