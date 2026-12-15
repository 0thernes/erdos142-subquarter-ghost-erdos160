/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

PALOMAR ISOLATED ZERO-IMPORT STATEMENT FILE (`Challenge.lean`) — Pillar 3.
Contains ONLY self-contained definitions and the 7 headline theorem statements (with `sorry`
stubs strictly matching `Solution.lean` byte-for-byte in signature). Zero external imports.
-/
module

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

/-! ### Headline Theorems (7 Targets) -/

/-- Target 1: Unconditional Rankin 1961 `k = 17` lower bound (`N ≤ 2^(150 * ⌊(log_2 N)^(1/5)⌋) * r_17(N)`). -/
theorem rankin_r17_lower (N : Nat) (hN : 2 ^ 32 ≤ N) :
    N ≤ 2 ^ (150 * iroot 5 (Nat.log2 N)) * r 17 N := by
  sorry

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
  sorry

/-- Target 3: Asymptotic persistence vs. two-index recurring-switch dichotomy on `[3, 16]`. -/
theorem adjacent_collapse_switch_dichotomy_3_to_16
    {a b C N0 : Nat}
    (hRoth : SubquarterRothBound a b C N0) :
    let Col (j N : Nat) : Prop :=
      2 ^ ((iroot b ((Nat.log2 N) ^ a) / C) / 15) * r j N ≤ r (j + 1) N
    (∃ j, 3 ≤ j ∧ j ≤ 16 ∧ ∃ M, ∀ N, M ≤ N → Col j N) ∨
    (∃ j1 j2, 3 ≤ j1 ∧ j1 ≤ 16 ∧ 3 ≤ j2 ∧ j2 ≤ 16 ∧ j1 ≠ j2 ∧
      (∀ M, ∃ N, M ≤ N ∧ Col j1 N) ∧ (∀ M, ∃ N, M ≤ N ∧ Col j2 N)) := by
  sorry

/-- Target 4: Unconditional Erdős #160 prefix `2/3` reduction (`2*(N/3) ≤ k * r_3(2*(N/3))`). -/
theorem erdos160_prefix_two_thirds_reduction {k N : Nat} {c : Nat → Nat}
    (hc : Is4APThreeColoring k N c) :
    2 * (N / 3) ≤ k * r 3 (2 * (N / 3)) := by
  sorry

/-- Target 5: Erdős #160 universal subquarter lift for ALL rational exponents `a / b` (including all `s < 1/4`). -/
theorem erdos160_subquarter_lift {a b C N0 k N : Nat} {c : Nat → Nat}
    (hRoth : GeneralRothUpper a b C N0)
    (hc : Is4APThreeColoring k N c)
    (hN_ge3 : 3 ≤ N)
    (hN_N0 : 2 * N0 ≤ N) :
    2 ^ (iroot b ((Nat.log2 N - 1) ^ a) / C) ≤ k := by
  sorry

/-- Target 6: Anti-lookup-table diagonalization barrier for bounded-complexity Hardy Exp-Log grammars. -/
theorem expLog_anti_lookup_barrier (S B : Nat) :
    ∃ K : Nat, ∃ T : Nat → Nat,
      ∀ e : ExpLogExpr, ParamsBounded B e → exprSize e ≤ S →
        ∃ i, i < K ∧ evalExpLog e i ≠ T i := by
  sorry

/-- Target 7: Power-log monomial eventual dominance (zero recrossing above explicit threshold). -/
theorem monomial_eventual_dominance {c1 c2 a1 a2 b u : Nat}
    (hc2 : 1 ≤ c2) (hb : 1 ≤ b) (ha : a1 < a2)
    (hu : (2 * (c1 + 1)) ^ b ≤ u) :
    c1 * iroot b (u ^ a1) < c2 * iroot b (u ^ a2) := by
  sorry

end AdjacentErdos160.Palomar
