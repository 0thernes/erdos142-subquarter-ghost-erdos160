/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR SOLUTION MODULE (`Solution.lean`) — Pillar 3.
Discharges all 7 headline theorems of `Challenge.lean` with ZERO `sorry`, ZERO custom axioms.
-/
module

public import AdjacentErdos160

@[expose] public section

namespace AdjacentErdos160.Palomar

/-- Count of `x < n` satisfying Boolean indicator `A x = true`. -/
def countBool (A : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => countBool A n + if A n then 1 else 0

/-- `A ⊆ [0, n)` contains no nontrivial `k`-term arithmetic progression. -/
def IsKAPFree (k n : Nat) (A : Nat → Bool) : Prop :=
  ∀ a d : Nat, 0 < d → (∀ i : Nat, i < k → a + i * d < n ∧ A (a + i * d) = true) → False

/-- Characterization of the exact maximum size `r_k(n)` of a `k`-AP-free subset of `[0, n)`. -/
def IsOptimalKAP (k n x : Nat) : Prop :=
  (∃ A, IsKAPFree k n A ∧ countBool A n = x) ∧
  (∀ A, IsKAPFree k n A → countBool A n ≤ x)

theorem countBool_le_n (A : Nat → Bool) : ∀ n : Nat, countBool A n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 =>
    Bool.casesOn (motive := fun b => countBool A n + (if b = true then 1 else 0) ≤ n + 1) (A n)
      (Nat.le_trans (countBool_le_n A n) (Nat.le_succ n))
      (Nat.succ_le_succ (countBool_le_n A n))

theorem exists_max_le (P : Nat → Prop) (h0 : P 0) :
    ∀ b : Nat, ∃ x, P x ∧ x ≤ b ∧ ∀ y, P y → y ≤ b → y ≤ x
  | 0 => Exists.intro 0 (And.intro h0 (And.intro (Nat.le_refl 0) (fun _y _hpy hy => hy)))
  | b + 1 =>
    Or.elim (Classical.em (P (b + 1)))
      (fun hx => Exists.intro (b + 1) (And.intro hx (And.intro (Nat.le_refl (b + 1)) (fun _y _hpy hy => hy))))
      (fun hnx =>
        Exists.elim (exists_max_le P h0 b) (fun x h =>
          Exists.intro x (And.intro h.1 (And.intro (Nat.le_trans h.2.1 (Nat.le_succ b)) (fun y hpy hyb =>
            Or.elim (Nat.eq_or_lt_of_le hyb)
              (fun heq => False.elim (hnx (Eq.subst heq hpy)))
              (fun hlt => h.2.2 y hpy (Nat.le_of_lt_succ hlt)))))))

theorem countBool_false : ∀ n : Nat, countBool (fun _m => false) n = 0
  | 0 => rfl
  | n + 1 => countBool_false n

theorem exists_optimalKAP (k n : Nat) (hk : 0 < k) : ∃ x, IsOptimalKAP k n x :=
  have h0 : ∃ A, IsKAPFree k n A ∧ countBool A n = 0 :=
    Exists.intro (fun _m => false)
      (And.intro
        (fun _a _d _hd hap => Bool.false_ne_true (hap 0 hk).2)
        (countBool_false n))
  Exists.elim (exists_max_le (fun x => ∃ A, IsKAPFree k n A ∧ countBool A n = x) h0 n)
    (fun x h =>
      Exists.intro x (And.intro h.1 (fun A hf => h.2.2 (countBool A n) (Exists.intro A (And.intro hf rfl)) (countBool_le_n A n))))

/-- Exact Szemerédi/Erdős–Turán interval extremum `r_k(n)` on `[0, n)` (totalized at `k = 0`). -/
noncomputable def r (k n : Nat) : Nat :=
  if h : 0 < k then Classical.choose (exists_optimalKAP k n h) else 0

/-- Constructive exact integer `s`-th root `⌊n^(1/s)⌋`. -/
def irootAux (s n : Nat) : Nat → Nat → Nat
  | 0, lo => lo
  | fuel + 1, lo => if (lo + 1) ^ s ≤ n then irootAux s n fuel (lo + 1) else lo

def iroot (s n : Nat) : Nat := irootAux s n n 0

/-- Parametric subquarter Roth upper bound hypothesis (`5 * a > b`). -/
def SubquarterRothBound (a b C N0 : Nat) : Prop :=
  1 ≤ b ∧ 1 ≤ C ∧ b < 5 * a ∧
  ∀ N, N0 ≤ N → 2 ^ (iroot b ((Nat.log2 N) ^ a) / C) * r 3 N ≤ N

/-- General rational-exponent Roth upper bound hypothesis (`s = a / b`). -/
def GeneralRothUpper (a b C N0 : Nat) : Prop :=
  1 ≤ b ∧ 1 ≤ C ∧
  ∀ M, N0 ≤ M → 2 ^ (iroot b ((Nat.log2 M) ^ a) / C) * r 3 M ≤ M

/-- Explicit log-scale threshold for `[3, 16]` collapse. -/
def collapseLogThreshold (_a b C H : Nat) : Nat :=
  let M := 2266 ^ 5 * 2 * H ^ 14 * (2 * C) ^ 5
  Nat.max 32 (M ^ b)

/-- Erdős #160 4-AP 3-coloring: `k`-coloring of `[0, N)` where every nontrivial 4-AP takes ≥ 3 colors. -/
def Is4APThreeColoring (k N : Nat) (c : Nat → Nat) : Prop :=
  (∀ x, x < N → c x < k) ∧
  (∀ a d, 0 < d → a + 3 * d < N →
    ∃ i1 i2 i3, i1 < 4 ∧ i2 < 4 ∧ i3 < 4 ∧
      c (a + i1 * d) ≠ c (a + i2 * d) ∧
      c (a + i1 * d) ≠ c (a + i3 * d) ∧
      c (a + i2 * d) ≠ c (a + i3 * d))

/-- Positive-cone Hardy Exp-Log AST (no lookup tables / piecewise cheats). -/
inductive ExpLogExpr : Type where
  | const (c : Nat) : ExpLogExpr
  | log2N : ExpLogExpr
  | log2Of (e : ExpLogExpr) : ExpLogExpr
  | pow (e : ExpLogExpr) (a : Nat) : ExpLogExpr
  | root (e : ExpLogExpr) (b : Nat) : ExpLogExpr
  | add (e1 e2 : ExpLogExpr) : ExpLogExpr
  | mul (e1 e2 : ExpLogExpr) : ExpLogExpr
  | divConst (e : ExpLogExpr) (d : Nat) : ExpLogExpr
  | exp2 (e : ExpLogExpr) : ExpLogExpr

def evalExpLog : ExpLogExpr → Nat → Nat
  | .const c, _ => c
  | .log2N, n => Nat.log2 n
  | .log2Of e, n => Nat.log2 (evalExpLog e n)
  | .pow e a, n => (evalExpLog e n) ^ a
  | .root e b, n => iroot (b + 1) (evalExpLog e n)
  | .add e1 e2, n => evalExpLog e1 n + evalExpLog e2 n
  | .mul e1 e2, n => evalExpLog e1 n * evalExpLog e2 n
  | .divConst e d, n => evalExpLog e n / (d + 1)
  | .exp2 e, n => 2 ^ (evalExpLog e n)

def exprSize : ExpLogExpr → Nat
  | .const _ => 1
  | .log2N => 1
  | .log2Of e => 1 + exprSize e
  | .pow e _ => 1 + exprSize e
  | .root e _ => 1 + exprSize e
  | .add e1 e2 => 1 + exprSize e1 + exprSize e2
  | .mul e1 e2 => 1 + exprSize e1 + exprSize e2
  | .divConst e _ => 1 + exprSize e
  | .exp2 e => 1 + exprSize e

def ParamsBounded (B : Nat) : ExpLogExpr → Prop
  | .const c => c < B
  | .log2N => True
  | .log2Of e => ParamsBounded B e
  | .pow e a => ParamsBounded B e ∧ a < B
  | .root e b => ParamsBounded B e ∧ b < B
  | .add e1 e2 => ParamsBounded B e1 ∧ ParamsBounded B e2
  | .mul e1 e2 => ParamsBounded B e1 ∧ ParamsBounded B e2
  | .divConst e d => ParamsBounded B e ∧ d < B
  | .exp2 e => ParamsBounded B e

/-! ### Definitional Bridges to Library Definitions -/

private theorem bridge_countBool (A : Nat → Bool) :
    ∀ n, countBool A n = AdjacentErdos160.countBool A n
  | 0 => rfl
  | n + 1 => by simp only [countBool, AdjacentErdos160.countBool, bridge_countBool A n]

private theorem bridge_irootAux (s n : Nat) :
    ∀ fuel lo, irootAux s n fuel lo = AdjacentErdos160.irootAux s n fuel lo
  | 0, _ => rfl
  | fuel + 1, lo => by simp only [irootAux, AdjacentErdos160.irootAux, bridge_irootAux s n fuel]

private theorem bridge_iroot (s n : Nat) : iroot s n = AdjacentErdos160.iroot s n :=
  bridge_irootAux s n n 0

private theorem bridge_r (k n : Nat) : r k n = AdjacentErdos160.r k n := by
  by_cases hk : 0 < k
  · simp only [r, AdjacentErdos160.r, hk, ↓reduceDIte]
    have h1 := Classical.choose_spec (exists_optimalKAP k n hk)
    have h2 := Classical.choose_spec (AdjacentErdos160.exists_optimalKAP k n hk)
    obtain ⟨A1, hf1, hc1⟩ := h1.1
    obtain ⟨A2, hf2, hc2⟩ := h2.1
    have hle1 : Classical.choose (exists_optimalKAP k n hk) ≤ Classical.choose (AdjacentErdos160.exists_optimalKAP k n hk) := by
      rw [← hc1, bridge_countBool]
      exact h2.2 A1 hf1
    have hle2 : Classical.choose (AdjacentErdos160.exists_optimalKAP k n hk) ≤ Classical.choose (exists_optimalKAP k n hk) := by
      rw [← hc2, ← bridge_countBool]
      exact h1.2 A2 hf2
    omega
  · simp [r, AdjacentErdos160.r, hk]

private def toLibExpr : ExpLogExpr → AdjacentErdos160.ExpLogExpr
  | .const c => .const c
  | .log2N => .log2N
  | .log2Of e => .log2Of (toLibExpr e)
  | .pow e a => .pow (toLibExpr e) a
  | .root e b => .root (toLibExpr e) b
  | .add e1 e2 => .add (toLibExpr e1) (toLibExpr e2)
  | .mul e1 e2 => .mul (toLibExpr e1) (toLibExpr e2)
  | .divConst e d => .divConst (toLibExpr e) d
  | .exp2 e => .exp2 (toLibExpr e)

private theorem bridge_eval (e : ExpLogExpr) (n : Nat) :
    evalExpLog e n = AdjacentErdos160.evalExpLog (toLibExpr e) n := by
  induction e with
  | const c => rfl
  | log2N => rfl
  | log2Of e ih => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih]
  | pow e a ih => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih]
  | root e b ih => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih, bridge_iroot]
  | add e1 e2 ih1 ih2 => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih1, ih2]
  | mul e1 e2 ih1 ih2 => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih1, ih2]
  | divConst e d ih => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih]
  | exp2 e ih => simp only [evalExpLog, toLibExpr, AdjacentErdos160.evalExpLog, ih]

private theorem bridge_size (e : ExpLogExpr) :
    exprSize e = AdjacentErdos160.exprSize (toLibExpr e) := by
  induction e with
  | const _ => rfl
  | log2N => rfl
  | log2Of _ ih => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih]
  | pow _ _ ih => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih]
  | root _ _ ih => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih]
  | add _ _ ih1 ih2 => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih1, ih2]
  | mul _ _ ih1 ih2 => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih1, ih2]
  | divConst _ _ ih => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih]
  | exp2 _ ih => simp only [exprSize, toLibExpr, AdjacentErdos160.exprSize, ih]

private theorem bridge_params {B : Nat} (e : ExpLogExpr) :
    ParamsBounded B e → AdjacentErdos160.ParamsBounded B (toLibExpr e) := by
  induction e with
  | const _ => exact id
  | log2N => exact id
  | log2Of _ ih => exact ih
  | pow _ _ ih => exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | root _ _ ih => exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | add _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | mul _ _ ih1 ih2 => exact fun ⟨h1, h2⟩ => ⟨ih1 h1, ih2 h2⟩
  | divConst _ _ ih => exact fun ⟨h1, h2⟩ => ⟨ih h1, h2⟩
  | exp2 _ ih => exact ih

/-! ### Discharged Headline Theorems (All 7 Targets — Zero `sorry`) -/

/-- Target 1: Unconditional Rankin 1961 `k = 17` lower bound (`N ≤ 2^(150 * ⌊(log_2 N)^(1/5)⌋) * r_17(N)`). -/
theorem rankin_r17_lower (N : Nat) (hN : 2 ^ 32 ≤ N) :
    N ≤ 2 ^ (150 * iroot 5 (Nat.log2 N)) * r 17 N := by
  rw [bridge_iroot, bridge_r]
  exact AdjacentErdos160.rankin_r17_lower N hN

/-- Target 2: Power-window simultaneous adjacent-ratio collapse inside `[3, 16]` (unconditional on Rankin). -/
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
  have hRoth' : AdjacentErdos160.SubquarterRothBound a b C N0 := by
    refine ⟨hRoth.1, hRoth.2.1, hRoth.2.2.1, fun N hN => ?_⟩
    have h := hRoth.2.2.2 N hN
    rwa [bridge_iroot, bridge_r] at h
  obtain ⟨m, hm, hΔ, hwin⟩ := AdjacentErdos160.adjacent_collapse_power_window_3_to_16 hRoth' hH hX_N0 hX_log
  refine ⟨m, hm, ?_, ?_⟩
  · simpa only [bridge_iroot] using hΔ
  · intro n hlo hhi
    simpa only [bridge_iroot, bridge_r] using hwin n hlo hhi

/-- Target 3: Asymptotic persistence vs. two-index recurring-switch dichotomy on `[3, 16]`. -/
theorem adjacent_collapse_switch_dichotomy_3_to_16
    {a b C N0 : Nat}
    (hRoth : SubquarterRothBound a b C N0) :
    let Col (j N : Nat) : Prop :=
      2 ^ ((iroot b ((Nat.log2 N) ^ a) / C) / 15) * r j N ≤ r (j + 1) N
    (∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ M, ∀ N, M ≤ N → Col j N) ∨
    (∃ j1 j2, 3 ≤ j1 ∧ j1 ≤ 16 ∧ 3 ≤ j2 ∧ j2 ≤ 16 ∧ j1 ≠ j2 ∧
      (∀ M, ∃ N, M ≤ N ∧ Col j1 N) ∧ (∀ M, ∃ N, M ≤ N ∧ Col j2 N)) := by
  have hRoth' : AdjacentErdos160.SubquarterRothBound a b C N0 := by
    refine ⟨hRoth.1, hRoth.2.1, hRoth.2.2.1, fun N hN => ?_⟩
    have h := hRoth.2.2.2 N hN
    rwa [bridge_iroot, bridge_r] at h
  simpa only [bridge_iroot, bridge_r] using
    AdjacentErdos160.adjacent_collapse_switch_dichotomy_3_to_16 hRoth'

/-- Target 4: Unconditional Erdős #160 prefix `2/3` reduction (`2*(N/3) ≤ k * r_3(2*(N/3))`). -/
theorem erdos160_prefix_two_thirds_reduction {k N : Nat} {c : Nat → Nat}
    (hc : Is4APThreeColoring k N c) :
    2 * (N / 3) ≤ k * r 3 (2 * (N / 3)) := by
  rw [bridge_r]
  exact AdjacentErdos160.erdos160_prefix_two_thirds_reduction hc

/-- Target 5: Erdős #160 universal subquarter lift for ALL rational exponents `a / b` (including all `s < 1/4`). -/
theorem erdos160_subquarter_lift {a b C N0 k N : Nat} {c : Nat → Nat}
    (hRoth : GeneralRothUpper a b C N0)
    (hc : Is4APThreeColoring k N c)
    (hN_ge3 : 3 ≤ N)
    (hN_N0 : 2 * N0 ≤ N) :
    2 ^ (iroot b ((Nat.log2 N - 1) ^ a) / C) ≤ k := by
  have hRoth' : AdjacentErdos160.GeneralRothUpper a b C N0 := by
    refine ⟨hRoth.1, hRoth.2.1, fun M hM => ?_⟩
    have h := hRoth.2.2 M hM
    rwa [bridge_iroot, bridge_r] at h
  have h1 := AdjacentErdos160.erdos160_subquarter_lift hRoth' hN_ge3 hN_N0
  have h2 := AdjacentErdos160.h160_le_of_coloring hc
  rw [bridge_iroot]
  exact Nat.le_trans h1 h2

/-- Target 6: Anti-lookup-table diagonalization barrier for bounded-complexity Hardy Exp-Log grammars. -/
theorem expLog_anti_lookup_barrier (S B : Nat) :
    ∃ K : Nat, ∃ T : Nat → Nat,
      ∀ e : ExpLogExpr, ParamsBounded B e → exprSize e ≤ S →
        ∃ i, i < K ∧ evalExpLog e i ≠ T i := by
  obtain ⟨T, hT⟩ := AdjacentErdos160.expLog_anti_lookup_barrier S B
  refine ⟨(AdjacentErdos160.allBoundedExprs B S).length, T, fun e hB hS => ?_⟩
  obtain ⟨i, hi, hne⟩ := hT (toLibExpr e) (bridge_params e hB) (by rw [← bridge_size e]; exact hS)
  exact ⟨i, hi, by rw [bridge_eval]; exact hne⟩

/-- Target 7: Power-log monomial eventual dominance (zero recrossing above explicit threshold). -/
theorem monomial_eventual_dominance {c1 c2 a1 a2 b u : Nat}
    (hc2 : 1 ≤ c2) (hb : 1 ≤ b) (ha : a1 < a2)
    (hu : (2 * (c1 + 1)) ^ b ≤ u) :
    c1 * iroot b (u ^ a1) < c2 * iroot b (u ^ a2) := by
  rw [bridge_iroot, bridge_iroot]
  exact AdjacentErdos160.monomial_eventual_dominance hc2 hb ha hu

end AdjacentErdos160.Palomar
