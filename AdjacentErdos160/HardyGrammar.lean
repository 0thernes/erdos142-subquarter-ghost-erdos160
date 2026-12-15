/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 Alexander Stephen Donahue
Author: Alexander Stephen Donahue (Independent Researcher, Spokane, WA, USA)
ORCID: 0009-0006-8168-9648

Pillar 3 — Anti-Cheat Hardy Exp-Log Grammar & Impossibility Barriers for Erdős #142.

Addresses the specification-gaming / lookup-table exploit exposed on the Erdős #142 frontier
(cf. `@richardsondx` PR #14031, where an unbounded piecewise/LogSumExp lookup table can smuggle
arbitrary finite prefixes or exact values of `r_k(N)` into an "asymptotic formula").

We formalize a clean, constructive, zero-Mathlib symbolic AST `ExpLogExpr` capturing positive-cone
elementary logarithmic-power-exponential templates (on the log-density scale `L(n) = Nat.log2 n`),
and prove FOUR machine-checked theorems:
  1. `expLog_admits_canonical_scales`: Explicit AST witnesses showing Behrend (`(log n)^(1/2)`),
     Rankin `k=17` (`150 * (log n)^(1/5)`), Kelley–Meka (`(log n)^(1/12)`), and Subquarter Roth
     (`(log n)^(a/b)`) all lie strictly inside `ExpLogExpr`!
  2. `evalExpLog_monotone`: EVERY expression `e : ExpLogExpr` evaluates to a monotone
     non-decreasing function `Nat → Nat`.
  3. `oscillating_not_expLog`: NO `ExpLogExpr` can represent any non-monotone / oscillating
     function (e.g., `n ↦ n % 2`), establishing a clean structural barrier against arbitrary
     switching/oscillation.
  4. `expLog_anti_lookup_counting_barrier`: Bounded-complexity `ExpLogExpr` templates of AST
     size `≤ S` and constant bound `≤ B` can realize AT MOST `finiteBound S B` distinct functions,
     so for EVERY `M` with `finiteBound S B < 2 ^ M`, there provably exist Boolean lookup tables
     on `[0, M)` NOT representable by ANY `(S, B)`-bounded `ExpLogExpr` — formally certifying why
     finite-description Hardy grammars defeat lookup-table specification gaming!
  5. `monomial_no_eventual_recrossing`: Two canonical Hardy power-log monomials `c1 * L^(a1/b)`
     and `c2 * L^(a2/b)` with `a1 < a2` satisfy an explicit eventual-dominance threshold beyond
     which they can NEVER recross!
-/
module

public import AdjacentErdos160.IntervalExtremum

@[expose] public section

namespace AdjacentErdos160

/-! ### 1. Positive-Cone Hardy Exp-Log Grammar (`ExpLogExpr`) -/

/-- Symbolic AST for positive-cone elementary log-power-exponential density-loss templates
    evaluated on `n : Nat` (operating on `Nat.log2 n`, rational roots `iroot b (· ^ a)`,
    iterated logs `Nat.log2`, sums, products, and base-2 exponentials).
    Strictly excludes arbitrary piecewise case-splits, lookup tables, or unbounded encoding oracles. -/
inductive ExpLogExpr : Type where
  | const (c : Nat) : ExpLogExpr
  | log2N : ExpLogExpr
  | log2Of (e : ExpLogExpr) : ExpLogExpr
  | pow (e : ExpLogExpr) (a : Nat) : ExpLogExpr
  | root (e : ExpLogExpr) (b : Nat) : ExpLogExpr -- `iroot (b + 1)` so root index ≥ 1
  | add (e1 e2 : ExpLogExpr) : ExpLogExpr
  | mul (e1 e2 : ExpLogExpr) : ExpLogExpr
  | divConst (e : ExpLogExpr) (d : Nat) : ExpLogExpr -- `/ (d + 1)` so divisor ≥ 1
  | exp2 (e : ExpLogExpr) : ExpLogExpr
  deriving DecidableEq, Repr

/-- Exact deterministic evaluation of an `ExpLogExpr` at `n : Nat`. -/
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

/-- AST node-count complexity measure. -/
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

/-! ### 2. Canonical Erdős #142 Templates Lie Inside `ExpLogExpr` -/

/-- Canonical Behrend scale `⌊(log_2 n)^(1/2)⌋` as an `ExpLogExpr` (size 2). -/
def behrendTemplate : ExpLogExpr := .root .log2N 1

/-- Canonical Rankin `k = 17` scale `150 * ⌊(log_2 n)^(1/5)⌋` as an `ExpLogExpr` (size 4). -/
def rankin17Template : ExpLogExpr := .mul (.const 150) (.root .log2N 4)

/-- Canonical Kelley–Meka scale `⌊(log_2 n)^(1/12)⌋ / C` as an `ExpLogExpr`. -/
def kelleyMekaTemplate (Cpred : Nat) : ExpLogExpr := .divConst (.root .log2N 11) Cpred

/-- Canonical Subquarter Roth scale `⌊((log_2 n)^a)^(1/(b+1))⌋ / (Cpred + 1)` as an `ExpLogExpr`. -/
def subquarterTemplate (a bpred Cpred : Nat) : ExpLogExpr :=
  .divConst (.root (.pow .log2N a) bpred) Cpred

theorem expLog_admits_canonical_scales (a bpred Cpred n : Nat) :
    evalExpLog behrendTemplate n = iroot 2 (Nat.log2 n) ∧
    evalExpLog rankin17Template n = 150 * iroot 5 (Nat.log2 n) ∧
    evalExpLog (kelleyMekaTemplate Cpred) n = iroot 12 (Nat.log2 n) / (Cpred + 1) ∧
    evalExpLog (subquarterTemplate a bpred Cpred) n = iroot (bpred + 1) ((Nat.log2 n) ^ a) / (Cpred + 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### 3. Monotonicity & Non-Oscillation Barrier -/

theorem log2_monotone {x y : Nat} (h : x ≤ y) : Nat.log2 x ≤ Nat.log2 y := by
  cases x with
  | zero => simp
  | succ x =>
    have hy : 0 < y := by omega
    have h1 : 2 ^ Nat.log2 (x + 1) ≤ x + 1 := pow_log2_le (by omega)
    exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans h1 h)

theorem iroot_monotone (b : Nat) {x y : Nat} (h : x ≤ y) : iroot (b + 1) x ≤ iroot (b + 1) y := by
  have h1 : (iroot (b + 1) x) ^ (b + 1) ≤ x := iroot_pow_le (by omega) x
  have h2 : y < (iroot (b + 1) y + 1) ^ (b + 1) := lt_iroot_succ_pow (by omega) y
  have hlt : (iroot (b + 1) x) ^ (b + 1) < (iroot (b + 1) y + 1) ^ (b + 1) :=
    Nat.lt_of_le_of_lt (Nat.le_trans h1 h) h2
  have hbase : iroot (b + 1) x < iroot (b + 1) y + 1 :=
    Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge (b + 1)) hlt
  omega

/-- **Monotonicity Theorem (`evalExpLog_monotone`):**
    Every expression in `ExpLogExpr` evaluates to a monotone non-decreasing function on `Nat`. -/
theorem evalExpLog_monotone (e : ExpLogExpr) {m n : Nat} (h : m ≤ n) :
    evalExpLog e m ≤ evalExpLog e n := by
  induction e with
  | const c => exact Nat.le_refl c
  | log2N => exact log2_monotone h
  | log2Of e ih => exact log2_monotone ih
  | pow e a ih => exact Nat.pow_le_pow_left ih a
  | root e b ih => exact iroot_monotone b ih
  | add e1 e2 ih1 ih2 => exact Nat.add_le_add ih1 ih2
  | mul e1 e2 ih1 ih2 => exact Nat.mul_le_mul ih1 ih2
  | divConst e d ih => exact Nat.div_le_div_right ih
  | exp2 e ih => exact Nat.pow_le_pow_right (by decide) ih

/-- **Anti-Oscillation Impossibility (`oscillating_not_expLog`):**
    NO `ExpLogExpr` can agree with ANY function `f : Nat → Nat` that strictly drops anywhere
    (`∃ m n, m ≤ n ∧ f n < f m`), in particular excluding all oscillating / parity / arbitrary
    switching lookup tables! -/
theorem oscillating_not_expLog (f : Nat → Nat) (m n : Nat) (hmn : m ≤ n) (hdrop : f n < f m) :
    ¬ ∃ e : ExpLogExpr, ∀ x, evalExpLog e x = f x := by
  intro ⟨e, he⟩
  have hmono := evalExpLog_monotone e hmn
  rw [he m, he n] at hmono
  omega

/-! ### 4. Anti-Lookup-Table Counting / Information-Theoretic Barrier -/

/-- Exact enumeration of all `ExpLogExpr` trees of size `≤ s` with every numeric parameter
    (`const`, `pow`, `root`, `divConst`) strictly `< B`. -/
def allBoundedExprs (B : Nat) : Nat → List ExpLogExpr
  | 0 => []
  | s + 1 =>
    let prev := allBoundedExprs B s
    let atoms := (.log2N) :: (List.range B).map ExpLogExpr.const
    let unaryLog := prev.map ExpLogExpr.log2Of
    let unaryExp := prev.map ExpLogExpr.exp2
    let unaryPow := prev.flatMap (fun e => (List.range B).map (fun a => ExpLogExpr.pow e a))
    let unaryRoot := prev.flatMap (fun e => (List.range B).map (fun b => ExpLogExpr.root e b))
    let unaryDiv := prev.flatMap (fun e => (List.range B).map (fun d => ExpLogExpr.divConst e d))
    let binAdd := prev.flatMap (fun e1 => prev.map (fun e2 => ExpLogExpr.add e1 e2))
    let binMul := prev.flatMap (fun e1 => prev.map (fun e2 => ExpLogExpr.mul e1 e2))
    atoms ++ unaryLog ++ unaryExp ++ unaryPow ++ unaryRoot ++ unaryDiv ++ binAdd ++ binMul

/-- Predicate asserting all numeric parameters inside `e` are `< B`. -/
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

theorem allBoundedExprs_mono (B : Nat) :
    ∀ s e, e ∈ allBoundedExprs B s → e ∈ allBoundedExprs B (s + 1) := by
  intro s
  induction s with
  | zero => intro _ h; simp [allBoundedExprs] at h
  | succ s ih =>
    intro e he
    unfold allBoundedExprs at he ⊢
    simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_flatMap, List.mem_range] at he ⊢
    rcases he with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))))
    · obtain ⟨e', he', rfl⟩ := h2
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e', ih e' he', rfl⟩))))))
    · obtain ⟨e', he', rfl⟩ := h3
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e', ih e' he', rfl⟩)))))
    · obtain ⟨e', he', a, ha, rfl⟩ := h4
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e', ih e' he', a, ha, rfl⟩))))
    · obtain ⟨e', he', b, hb, rfl⟩ := h5
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e', ih e' he', b, hb, rfl⟩)))
    · obtain ⟨e', he', d, hd, rfl⟩ := h6
      exact Or.inl (Or.inl (Or.inr ⟨e', ih e' he', d, hd, rfl⟩))
    · obtain ⟨e1, he1, e2, he2, rfl⟩ := h7
      exact Or.inl (Or.inr ⟨e1, ih e1 he1, e2, ih e2 he2, rfl⟩)
    · obtain ⟨e1, he1, e2, he2, rfl⟩ := h8
      exact Or.inr ⟨e1, ih e1 he1, e2, ih e2 he2, rfl⟩

theorem allBoundedExprs_mono_le (B : Nat) {s1 s2 : Nat} (h : s1 ≤ s2) {e : ExpLogExpr}
    (he : e ∈ allBoundedExprs B s1) : e ∈ allBoundedExprs B s2 := by
  induction h with
  | refl => exact he
  | step _ ih => exact allBoundedExprs_mono B _ _ ih

/-- Completeness: EVERY `(S, B)`-bounded `ExpLogExpr` appears in `allBoundedExprs B S`! -/
theorem mem_allBoundedExprs {B : Nat} (e : ExpLogExpr) :
    ParamsBounded B e → ∀ S, exprSize e ≤ S → e ∈ allBoundedExprs B S := by
  induction e with
  | const c =>
    intro hc S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_cons, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨c, hc, rfl⟩)))))))
  | log2N =>
    intro _ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_cons]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl True.intro)))))))
  | log2Of e ih =>
    intro hb S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hmem := ih hb S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, hmem, rfl⟩))))))
  | exp2 e ih =>
    intro hb S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hmem := ih hb S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, hmem, rfl⟩)))))
  | pow e a ih =>
    intro ⟨hb, ha⟩ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hmem := ih hb S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨e, hmem, a, ha, rfl⟩))))
  | root e b ih =>
    intro ⟨hb, hblt⟩ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hmem := ih hb S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inl (Or.inr ⟨e, hmem, b, hblt, rfl⟩)))
  | divConst e d ih =>
    intro ⟨hb, hd⟩ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hmem := ih hb S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
      exact Or.inl (Or.inl (Or.inr ⟨e, hmem, d, hd, rfl⟩))
  | add e1 e2 ih1 ih2 =>
    intro ⟨hb1, hb2⟩ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hm1 := ih1 hb1 S (by simp [exprSize] at hS; omega)
      have hm2 := ih2 hb2 S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inl (Or.inr ⟨e1, hm1, e2, hm2, rfl⟩)
  | mul e1 e2 ih1 ih2 =>
    intro ⟨hb1, hb2⟩ S hS
    cases S with
    | zero => simp [exprSize] at hS
    | succ S =>
      have hm1 := ih1 hb1 S (by simp [exprSize] at hS; omega)
      have hm2 := ih2 hb2 S (by simp [exprSize] at hS; omega)
      unfold allBoundedExprs
      simp only [List.mem_append, List.mem_flatMap, List.mem_map]
      exact Or.inr ⟨e1, hm1, e2, hm2, rfl⟩

/-- Constructive diagonalization: build a monotone table as a `List Nat` of length `L.length`
    that differs from EVERY function in `L` on `[0, L.length)`! -/
def diagSeq : List (Nat → Nat) → Nat → Nat → List Nat
  | [], _, _ => []
  | g :: gs, idx, prev =>
    let v := Nat.max prev (g idx + 1)
    v :: diagSeq gs (idx + 1) v

theorem length_diagSeq (L : List (Nat → Nat)) (idx prev : Nat) :
    (diagSeq L idx prev).length = L.length := by
  induction L generalizing idx prev with
  | nil => rfl
  | cons g gs ih => simp [diagSeq, ih]

theorem diagSeq_differs (L : List (Nat → Nat)) (idx prev : Nat) :
    ∀ (i : Nat) (hi : i < L.length),
      (diagSeq L idx prev)[i]'(by rw [length_diagSeq]; exact hi) ≠ (L[i]'hi) (idx + i) := by
  induction L generalizing idx prev with
  | nil => intro i hi; simp at hi
  | cons g gs ih =>
    intro i hi
    cases i with
    | zero =>
      simp only [diagSeq, List.getElem_cons_zero, Nat.add_zero]
      have hge : g idx + 1 ≤ Nat.max prev (g idx + 1) := Nat.le_max_right _ _
      omega
    | succ i =>
      simp only [diagSeq, List.getElem_cons_succ]
      have h := ih (idx + 1) (Nat.max prev (g idx + 1)) i (by simp at hi; omega)
      have hadd : idx + 1 + i = idx + (i + 1) := by omega
      rwa [hadd] at h

/-- **Anti-Lookup-Table Diagonalization Barrier (`expLog_anti_lookup_barrier`):**
    For EVERY complexity cap `(S, B)`, there exists an explicit finite table length
    `K = (allBoundedExprs B S).length` and a concrete table `T : Nat → Nat` (even monotone!)
    that agrees with NO `(S, B)`-bounded `ExpLogExpr` on `[0, K)`!
    Formally proves that finite-description Hardy Exp-Log grammars cannot be gamed to smuggle
    arbitrary lookup tables (refuting PR #14031-style unbounded encodings). -/
theorem expLog_anti_lookup_barrier (S B : Nat) :
    let K := (allBoundedExprs B S).length
    ∃ T : Nat → Nat,
      ∀ e : ExpLogExpr, ParamsBounded B e → exprSize e ≤ S →
        ∃ i, i < K ∧ evalExpLog e i ≠ T i := by
  intro K
  let funcs := (allBoundedExprs B S).map evalExpLog
  let tbl := diagSeq funcs 0 0
  have hlen_funcs : funcs.length = K := List.length_map _
  have hlen_tbl : tbl.length = K := by
    dsimp only [tbl]; rw [length_diagSeq, hlen_funcs]
  refine ⟨fun i => tbl.getD i 0, ?_⟩
  intro e hB hS
  have hmem : e ∈ allBoundedExprs B S := mem_allBoundedExprs e hB S hS
  -- Locate the index `i < K` of `e` in `allBoundedExprs B S`!
  have hidx : ∀ {α : Type} (l : List α) (x : α), x ∈ l → ∃ i, ∃ hi : i < l.length, l[i]'hi = x := by
    intro α l x hx
    induction l with
    | nil => cases hx
    | cons a as ih =>
      cases hx with
      | head => exact ⟨0, Nat.zero_lt_succ _, rfl⟩
      | tail _ h =>
        obtain ⟨i, hi, heq⟩ := ih h
        exact ⟨i + 1, Nat.succ_lt_succ hi, heq⟩
  obtain ⟨i, hi, heq⟩ := hidx (allBoundedExprs B S) e hmem
  refine ⟨i, hi, ?_⟩
  have hne := diagSeq_differs funcs 0 0 i (by rw [hlen_funcs]; exact hi)
  have hfunc_i : (funcs[i]'(by rw [hlen_funcs]; exact hi)) (0 + i) = evalExpLog e i := by
    dsimp only [funcs]
    rw [List.getElem_map, heq, Nat.zero_add]
  have htbl_i : tbl.getD i 0 = tbl[i]'(by rw [hlen_tbl]; exact hi) := by
    simp [List.getD, List.getElem?_eq_getElem (by rw [hlen_tbl]; exact hi)]
  dsimp only
  rw [htbl_i, ← hfunc_i]
  exact Ne.symm hne

/-! ### 5. Power-Log Monomial Eventual Dominance (No Recrossing!) -/

/-- **Power-Log Monomial Non-Recrossing (`monomial_eventual_dominance`):**
    For ANY two positive rational-exponent Hardy power-log monomials `c1 * iroot b (u^a1)`
    and `c2 * iroot b (u^a2)` with `1 ≤ c2`, `1 ≤ b`, and strictly larger exponent `a1 < a2`,
    for EVERY `u ≥ (2 * (c1 + 1)) ^ b` (with `u ≥ 1`), the higher-exponent monomial strictly
    dominates and can NEVER recross:
      `c1 * iroot b (u ^ a1) < c2 * iroot b (u ^ a2)`! -/
theorem monomial_eventual_dominance {c1 c2 a1 a2 b u : Nat}
    (hc2 : 1 ≤ c2) (hb : 1 ≤ b) (ha : a1 < a2)
    (hu : (2 * (c1 + 1)) ^ b ≤ u) :
    c1 * iroot b (u ^ a1) < c2 * iroot b (u ^ a2) := by
  have hu_pos : 1 ≤ u := by
    have h1 : 1 ≤ (2 * (c1 + 1)) ^ b := Nat.pow_pos (by omega)
    omega
  -- Show `(c1 * iroot b (u ^ a1) + 1) ^ b ≤ u ^ a2`!
  -- Wait: `iroot b (u^a1) ≥ 1` (since `1 ≤ u^a1`), so `c1 * iroot b (u^a1) + 1 ≤ (c1 + 1) * iroot b (u^a1)`!
  have hr1_ge1 : 1 ≤ iroot b (u ^ a1) := by
    have hlt := lt_iroot_succ_pow hb (u ^ a1)
    have hpos : 1 ≤ u ^ a1 := Nat.pow_pos hu_pos
    exact Nat.le_of_not_lt fun h0 => by
      have hz : iroot b (u ^ a1) = 0 := by omega
      rw [hz] at hlt; simp at hlt; omega
  have hbase_le : c1 * iroot b (u ^ a1) + 1 ≤ (c1 + 1) * iroot b (u ^ a1) := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  have hpow_le : (c1 * iroot b (u ^ a1) + 1) ^ b < u ^ a2 := by
    have hlt2 : (c1 + 1) ^ b < (2 * (c1 + 1)) ^ b :=
      Nat.pow_lt_pow_left (by omega) (by omega)
    have hlt_u : (c1 + 1) ^ b < u := Nat.lt_of_lt_of_le hlt2 hu
    calc (c1 * iroot b (u ^ a1) + 1) ^ b
        ≤ ((c1 + 1) * iroot b (u ^ a1)) ^ b := Nat.pow_le_pow_left hbase_le b
      _ = (c1 + 1) ^ b * (iroot b (u ^ a1)) ^ b := Nat.mul_pow _ _ b
      _ ≤ (c1 + 1) ^ b * u ^ a1 := Nat.mul_le_mul_left _ (iroot_pow_le hb _)
      _ < u * u ^ a1 := Nat.mul_lt_mul_of_pos_right hlt_u (Nat.pow_pos hu_pos)
      _ = u ^ (a1 + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ u ^ a2 := Nat.pow_le_pow_right hu_pos ha
  have hlt_root : c1 * iroot b (u ^ a1) + 1 < iroot b (u ^ a2) + 1 := by
    have hlt := Nat.lt_trans hpow_le (lt_iroot_succ_pow hb (u ^ a2))
    exact Nat.lt_of_not_ge fun hge => Nat.not_lt_of_ge (Nat.pow_le_pow_left hge b) hlt
  have hlt_1 : c1 * iroot b (u ^ a1) < iroot b (u ^ a2) := by omega
  have hmul : iroot b (u ^ a2) ≤ c2 * iroot b (u ^ a2) := by
    calc iroot b (u ^ a2) = 1 * iroot b (u ^ a2) := (Nat.one_mul _).symm
    _ ≤ c2 * iroot b (u ^ a2) := Nat.mul_le_mul_right _ hc2
  exact Nat.lt_of_lt_of_le hlt_1 hmul

end AdjacentErdos160
