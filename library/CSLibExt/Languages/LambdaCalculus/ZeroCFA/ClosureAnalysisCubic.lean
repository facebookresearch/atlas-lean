/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.ZeroCFA.CubicCost

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Closure analysis (0-CFA) and the cubic algorithm

The cubic algorithm of Møller and Schwartzbach computes the least solution of a finite list of
constraints `t ∈ x` and `t ∈ x ⟹ y ⊆ z`, and the constraints of closure analysis are such a list.
This module proves that the charged solver `CubicCost.run cs` computes the state
`SolverState.run (fuel cs) cs`, ends with an empty work-list and returns the least solution of
`cs`. For one constant `C` (here `240`), its charge is at most `C * (m + (t + 1) * (v + 1) ^ 2)`
on every list of `m` constraints that mentions `t` tokens and `v` variables, and at most
`C * n ^ 3` on the closure-analysis constraints of a program with `n` nodes.

## Main results

* `closureAnalysis_cubic'`: these results, together with the closure of solutions under
  intersections, the uniqueness of the least solution and a description of the closure-analysis
  constraints, for every labelled program, whatever its labels and binders.
* `closureAnalysis_cubic`: the same results for well-labelled programs with unique binders, as the
  source assumes.

## Implementation notes

The charge is bounded by an amortized argument. Every charged operation keeps an invariant: the
solution lists are duplicate-free lists of tokens of the input, the successor lists are
duplicate-free lists of its variables, the registered conditional pairs are pairs of its
variables, and the token of every work-list pair is in the solution of its variable. For token
insertion, edge insertion, propagation and the processing of a constraint, the charge plus the
change of a credit is at most `1`, `2`, `1` and `9` respectively, plus the growth of the state:

* the credit prepays `5 + 2 * v` for each work-list pair, for its removal and the scan of the
  successors of its variable, and `3` for each registered pair that has not fired yet; a
  registered pair fires once, when its guard pair leaves the work-list, and a guard pair enters
  the work-list once, when its token is first found;
* the growth weighs the pairs of a token and a variable found so far, at most `t * v`, by
  `9 + 2 * v`, and the edges, at most `v * v`, by `2 + 2 * t`.

Summing over the run bounds the charge by `12 * (m + (t + 1) * (v + 1) ^ 2)`. A program with `n`
nodes has at most `2 * n ^ 2` closure-analysis constraints, at most `n` tokens (labels of its
abstractions) and at most `2 * n` constraint variables (those of its nodes and of its binders),
which gives the bound `240 * n ^ 3`.

## References

* [A. Møller and M. I. Schwartzbach, *Static Program Analysis* (§10.1, §10.2)][moller2026spa]
-/

public section

set_option autoImplicit false

namespace Cslib.Languages.LambdaCalculus.ZeroCFA

/-! ### The charged solver computes the states of `SolverState.run` -/

/-- **States of a charged fold.** The state of a charged fold is the fold of the states. -/
private theorem fst_fold {T V X : Type*} (step : SolverState T V → X → CubicCost.Execution T V)
    (r : CubicCost.Execution T V) (xs : List X) :
    (CubicCost.fold step r xs).1 = xs.foldl (fun s a => (step s a).1) r.1 := by
  induction xs generalizing r with
  | nil => rfl
  | cons a xs ih => exact ih _

/-- **States of charged token insertion.** -/
private theorem fst_addToken {T V : Type*} [DecidableEq T] [DecidableEq V] (s : SolverState T V)
    (t : T) (x : V) : (CubicCost.addToken s t x).1 = s.addToken t x :=
  rfl

/-- **States of charged edge insertion.** -/
private theorem fst_addEdge {T V : Type*} [DecidableEq T] [DecidableEq V] (s : SolverState T V)
    (x y : V) : (CubicCost.addEdge s x y).1 = s.addEdge x y := by
  unfold CubicCost.addEdge SolverState.addEdge
  split_ifs
  · exact fst_fold _ _ _
  · rfl

/-- **States of a charged propagation step.** -/
private theorem fst_propagateStep {T V : Type*} [DecidableEq T] [DecidableEq V]
    (s : SolverState T V) (t : T) (x : V) :
    (CubicCost.propagateStep s t x).1 = s.propagateStep t x := by
  simp only [CubicCost.propagateStep, SolverState.propagateStep, fst_fold, fst_addEdge,
    fst_addToken]

/-- **One iteration of charged propagation.** -/
private theorem propagate_succ_cons {T V : Type*} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (sol : V → List T) (succ : V → List V) (cond : V → T → List (V × V)) (t : T) (x : V)
    (w : List (T × V)) (c : ℕ) :
    CubicCost.propagate (n + 1) (⟨sol, succ, cond, (t, x) :: w⟩, c) =
      CubicCost.propagate n ((CubicCost.propagateStep ⟨sol, succ, cond, w⟩ t x).1,
        c + 3 + (CubicCost.propagateStep ⟨sol, succ, cond, w⟩ t x).2) :=
  rfl

/-- **States of charged propagation.** -/
private theorem fst_propagate {T V : Type*} [DecidableEq T] [DecidableEq V] (n : ℕ) :
    ∀ r : CubicCost.Execution T V, (CubicCost.propagate n r).1 = SolverState.propagate n r.1 := by
  induction n with
  | zero => intro r; rfl
  | succ n ih =>
    rintro ⟨⟨sol, succ, cond, _ | ⟨⟨t, x⟩, w⟩⟩, c⟩
    · rfl
    · have e : SolverState.propagate (n + 1) (⟨sol, succ, cond, (t, x) :: w⟩ : SolverState T V) =
          SolverState.propagate n ((⟨sol, succ, cond, w⟩ : SolverState T V).propagateStep t x) :=
        rfl
      rw [propagate_succ_cons, e, ih, fst_propagateStep]

/-- **States of charged constraint processing.** -/
private theorem fst_process {T V : Type*} [DecidableEq T] [DecidableEq V] (n : ℕ)
    (s : SolverState T V) (c : Constraint T V) :
    (CubicCost.process n s c).1 = s.process n c := by
  cases c with
  | mem t x => exact fst_propagate n _
  | cond t x y z =>
    by_cases h : t ∈ s.sol x
    · simp only [CubicCost.process, SolverState.process, ite_eq_left h, fst_propagate,
        fst_addEdge]
    · simp only [CubicCost.process, SolverState.process, ite_eq_right h]

/-- **States of the charged run.** `CubicCost.run` computes the state of `SolverState.run`. -/
private theorem fst_run {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) : (CubicCost.run cs).1 = SolverState.run (fuel cs) cs := by
  simp only [CubicCost.run, fst_fold, fst_process]
  rfl

/-! ### The invariant and the potential -/

/-- **The invariant of the charged run.** Over the tokens `A` and the variables `B`, the
solution and successor lists are duplicate-free and lie in `A` and `B`, the registered pairs lie
in `B`, and the token of every work-list pair is in the solution of its variable. -/
private def CostInv {T V : Type*} (A : Finset T) (B : Finset V) (s : SolverState T V) : Prop :=
  (∀ x, (s.sol x).Nodup ∧ ∀ t ∈ s.sol x, t ∈ A) ∧
    (∀ x, (s.succ x).Nodup ∧ ∀ y ∈ s.succ x, y ∈ B) ∧
    (∀ x t, ∀ p ∈ s.cond x t, p.1 ∈ B ∧ p.2 ∈ B) ∧ ∀ p ∈ s.work, p.1 ∈ s.sol p.2

/-- **Unfired registered pairs.** The number of registered pairs of the work-list pairs, plus the
number of registered pairs of the pairs `(t, x)` of `A ×ˢ B` with `t` not yet in the solution of
`x`. -/
private def unfired {T V : Type*} [DecidableEq T] (A : Finset T) (B : Finset V)
    (s : SolverState T V) : ℕ :=
  (s.work.map fun p => (s.cond p.2 p.1).length).sum +
    ∑ p ∈ A ×ˢ B, if p.1 ∈ s.sol p.2 then 0 else (s.cond p.2 p.1).length

/-- **Credit.** The prepaid charge: `5 + 2 * B.card` for each work-list pair, for its removal and
the enumeration of the successors, and `3` for each unfired registered pair. -/
private def credit {T V : Type*} [DecidableEq T] (A : Finset T) (B : Finset V)
    (s : SolverState T V) : ℕ :=
  (5 + 2 * B.card) * s.work.length + 3 * unfired A B s

/-- **Growth.** The pairs of a token and a variable found so far, weighted by `9 + 2 * B.card`,
and the edges, weighted by `2 + 2 * A.card`. -/
private def growth {T V : Type*} (A : Finset T) (B : Finset V) (s : SolverState T V) : ℕ :=
  (9 + 2 * B.card) * ∑ x ∈ B, (s.sol x).length + (2 + 2 * A.card) * ∑ x ∈ B, (s.succ x).length

/-- **Amortized charge.** Started from the state `s` with charge `c`, the execution `r` keeps
the invariant, and its charge and credit exceed `c` and the credit of `s` by at most `k` plus the
growth from `s` to the state of `r`. -/
private def Amort {T V : Type*} [DecidableEq T] (A : Finset T) (B : Finset V)
    (s : SolverState T V) (c : ℕ) (r : CubicCost.Execution T V) (k : ℕ) : Prop :=
  CostInv A B r.1 ∧ r.2 + credit A B r.1 + growth A B s ≤ c + credit A B s + growth A B r.1 + k

/-- **Changing a sum at one point.** If `f` and `g` agree on `S` away from `i ∈ S`, their sums
over `S` differ as their values at `i`. -/
private theorem sum_add_of_eq_off {ι : Type*} {S : Finset ι} {f g : ι → ℕ} {i : ι}
    (hi : i ∈ S) (h : ∀ j ∈ S, j ≠ i → f j = g j) :
    ∑ j ∈ S, f j + g i = ∑ j ∈ S, g j + f i := by
  classical
  have e : ∑ j ∈ S.erase i, f j = ∑ j ∈ S.erase i, g j :=
    Finset.sum_congr rfl fun j hj => h j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)
  rw [← Finset.sum_erase_add S f hi, ← Finset.sum_erase_add S g hi, e]
  omega

/-- **Total length after adding an entry at one point.** -/
private theorem sum_length_update_cons {V X : Type*} [DecidableEq V] {B : Finset V}
    {f : V → List X} {x : V} (hx : x ∈ B) (a : X) :
    ∑ w ∈ B, (Function.update f x (a :: f x) w).length = ∑ w ∈ B, (f w).length + 1 := by
  have := sum_add_of_eq_off (S := B) (i := x)
    (f := fun w => (Function.update f x (a :: f x) w).length) (g := fun w => (f w).length) hx
    fun w _ hw => by simp only [Function.update_of_ne hw]
  simp only [Function.update_self, List.length_cons] at this
  omega

/-- **Membership after adding an entry at one point.** -/
private theorem mem_update_cons {V X : Type*} [DecidableEq V] {f : V → List X} {x w : V}
    {a b : X} : a ∈ Function.update f x (b :: f x) w ↔ a ∈ f w ∨ (w = x ∧ a = b) := by
  by_cases hw : w = x
  · subst hw
    simp [or_comm]
  · simp [hw]

/-- **Membership after registering a pair.** -/
private theorem mem_update_update {T V : Type*} [DecidableEq T] [DecidableEq V]
    {c : V → T → List (V × V)} {x w : V} {t t' : T} {p q : V × V} :
    p ∈ Function.update c x (Function.update (c x) t (q :: c x t)) w t' ↔
      p ∈ c w t' ∨ (w = x ∧ t' = t ∧ p = q) := by
  by_cases hw : w = x
  · subst hw
    by_cases ht : t' = t
    · subst ht
      simp [or_comm]
    · simp [ht]
  · simp [hw]

/-- **Solution lists are short.** Under the invariant, a solution list has at most `A.card`
entries. -/
private theorem sol_length_le {T V : Type*} {A : Finset T} {B : Finset V}
    {s : SolverState T V} (hs : CostInv A B s) (x : V) : (s.sol x).length ≤ A.card := by
  classical
  rw [← List.toFinset_card_of_nodup (hs.1 x).1]
  exact Finset.card_le_card fun a ha => (hs.1 x).2 a (List.mem_toFinset.1 ha)

/-- **Successor lists are short.** Under the invariant, a successor list has at most `B.card`
entries. -/
private theorem succ_length_le {T V : Type*} {A : Finset T} {B : Finset V}
    {s : SolverState T V} (hs : CostInv A B s) (x : V) : (s.succ x).length ≤ B.card := by
  classical
  rw [← List.toFinset_card_of_nodup (hs.2.1 x).1]
  exact Finset.card_le_card fun a ha => (hs.2.1 x).2 a (List.mem_toFinset.1 ha)

/-! ### Changes of the potential -/

/-- **Growth after adding a new token.** -/
private theorem growth_addToken {T V : Type*} [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x : V} (hx : x ∈ B) :
    growth A B
        { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work } =
      growth A B s + (9 + 2 * B.card) := by
  simp only [growth, sum_length_update_cons hx]
  ring

/-- **Growth after adding a new edge.** -/
private theorem growth_addSucc {T V : Type*} [DecidableEq V] {A : Finset T} {B : Finset V}
    {s : SolverState T V} {x y : V} (hx : x ∈ B) :
    growth A B { s with succ := Function.update s.succ x (y :: s.succ x) } =
      growth A B s + (2 + 2 * A.card) := by
  simp only [growth, sum_length_update_cons hx]
  ring

/-- **Adding a new token keeps the unfired pairs.** The registered pairs of the new token move
from the absent guards to the work-list. -/
private theorem unfired_addToken {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x : V} (ht : t ∈ A) (hx : x ∈ B)
    (h : t ∉ s.sol x) :
    unfired A B { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work } =
      unfired A B s := by
  have key := sum_add_of_eq_off (S := A ×ˢ B) (i := (t, x))
    (f := fun p => if p.1 ∈ Function.update s.sol x (t :: s.sol x) p.2 then 0
      else (s.cond p.2 p.1).length)
    (g := fun p => if p.1 ∈ s.sol p.2 then 0 else (s.cond p.2 p.1).length)
    (Finset.mem_product.2 ⟨ht, hx⟩) fun p _ hp => by
      have e : p.1 ∈ Function.update s.sol x (t :: s.sol x) p.2 ↔ p.1 ∈ s.sol p.2 := by
        rw [mem_update_cons]
        exact ⟨fun h' => h'.elim id fun h'' => absurd (Prod.ext h''.2 h''.1) hp, Or.inl⟩
      simp only [e]
  simp only [Function.update_self, List.mem_cons_self, h, ↓reduceIte, add_zero] at key
  simp only [unfired, List.map_cons, List.sum_cons]
  omega

/-- **Credit after adding a new token.** -/
private theorem credit_addToken {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x : V} (ht : t ∈ A) (hx : x ∈ B)
    (h : t ∉ s.sol x) :
    credit A B
        { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work } =
      credit A B s + (5 + 2 * B.card) := by
  simp only [credit, unfired_addToken ht hx h, List.length_cons]
  ring

/-- **Credit after removing a work-list pair.** The removal releases the credit of the pair and
of its registered pairs. -/
private theorem credit_pop {T V : Type*} [DecidableEq T] {A : Finset T} {B : Finset V}
    (sol : V → List T) (succ : V → List V) (cond : V → T → List (V × V)) (t : T) (x : V)
    (w : List (T × V)) :
    credit A B ⟨sol, succ, cond, (t, x) :: w⟩ =
      credit A B ⟨sol, succ, cond, w⟩ + (5 + 2 * B.card) + 3 * (cond x t).length := by
  simp only [credit, unfired, List.map_cons, List.sum_cons, List.length_cons]
  ring

/-- **Credit after registering a pair whose guard is absent.** -/
private theorem credit_addCond {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x y z : V}
    (hw : ∀ p ∈ s.work, p.1 ∈ s.sol p.2) (ht : t ∈ A) (hx : x ∈ B) (h : t ∉ s.sol x) :
    credit A B { s with cond := (Function.update s.cond x
        (Function.update (s.cond x) t ((y, z) :: s.cond x t))) } = credit A B s + 3 := by
  have hne : ∀ w t', ¬(w = x ∧ t' = t) → Function.update s.cond x
      (Function.update (s.cond x) t ((y, z) :: s.cond x t)) w t' = s.cond w t' := by
    intro w t' hwt
    by_cases hw' : w = x
    · subst hw'
      rw [Function.update_self, Function.update_of_ne fun e => hwt ⟨rfl, e⟩]
    · rw [Function.update_of_ne hw']
  have hmap : (s.work.map fun p => (Function.update s.cond x
      (Function.update (s.cond x) t ((y, z) :: s.cond x t)) p.2 p.1).length) =
      s.work.map fun p => (s.cond p.2 p.1).length :=
    List.map_congr_left fun p hp => by
      rw [hne p.2 p.1 fun ⟨e₁, e₂⟩ => h (by rw [← e₁, ← e₂]; exact hw p hp)]
  have key := sum_add_of_eq_off (S := A ×ˢ B) (i := (t, x))
    (f := fun p => if p.1 ∈ s.sol p.2 then 0 else (Function.update s.cond x
      (Function.update (s.cond x) t ((y, z) :: s.cond x t)) p.2 p.1).length)
    (g := fun p => if p.1 ∈ s.sol p.2 then 0 else (s.cond p.2 p.1).length)
    (Finset.mem_product.2 ⟨ht, hx⟩) fun p _ hp => by
      rw [hne p.2 p.1 fun ⟨e₁, e₂⟩ => hp (Prod.ext e₂ e₁)]
  simp only [h, ↓reduceIte, Function.update_self, List.length_cons] at key
  simp only [credit, unfired, hmap]
  omega

/-- **The initial state satisfies the invariant.** -/
private theorem costInv_init {T V : Type*} (A : Finset T) (B : Finset V) :
    CostInv A B (SolverState.init : SolverState T V) := by
  refine ⟨fun x => ?_, fun x => ?_, fun x t p hp => ?_, fun p hp => ?_⟩ <;>
    simp_all [SolverState.init]

/-- **The initial credit.** -/
private theorem credit_init {T V : Type*} [DecidableEq T] (A : Finset T) (B : Finset V) :
    credit A B (SolverState.init : SolverState T V) = 0 := by
  simp [credit, unfired, SolverState.init]

/-- **The initial growth.** -/
private theorem growth_init {T V : Type*} (A : Finset T) (B : Finset V) :
    growth A B (SolverState.init : SolverState T V) = 0 := by
  simp [growth, SolverState.init]

/-! ### Amortized charges of the operations -/

/-- **Adding a token that is present.** -/
private theorem addToken_of_mem {T V : Type*} [DecidableEq T] [DecidableEq V]
    {s : SolverState T V} {t : T} {x : V} (h : t ∈ s.sol x) : s.addToken t x = s :=
  ite_eq_left h

/-- **Adding a new token.** -/
private theorem addToken_of_notMem {T V : Type*} [DecidableEq T] [DecidableEq V]
    {s : SolverState T V} {t : T} {x : V} (h : t ∉ s.sol x) :
    s.addToken t x =
      { s with sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work } :=
  ite_eq_right h

/-- **Charged token insertion.** Its amortized charge is `1`. -/
private theorem amort_addToken {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {t : T} {x : V} (hs : CostInv A B s) (ht : t ∈ A)
    (hx : x ∈ B) : Amort A B s 0 (CubicCost.addToken s t x) 1 := by
  by_cases h : t ∈ s.sol x
  · have e : CubicCost.addToken s t x = (s, 1) := by
      simp only [CubicCost.addToken, addToken_of_mem h, h, ↓reduceIte]
    rw [e]
    exact ⟨hs, by dsimp only; omega⟩
  · have e : CubicCost.addToken s t x = ({ s with
        sol := Function.update s.sol x (t :: s.sol x), work := (t, x) :: s.work }, 5) := by
      simp only [CubicCost.addToken, addToken_of_notMem h, h, ↓reduceIte]
    rw [e]
    refine ⟨⟨fun w => ?_, hs.2.1, hs.2.2.1, fun p hp => ?_⟩, ?_⟩
    · by_cases hw : w = x
      · subst hw
        simp only [Function.update_self]
        exact ⟨List.nodup_cons.2 ⟨h, (hs.1 w).1⟩, fun a ha =>
          (List.mem_cons.1 ha).elim (fun e => e ▸ ht) ((hs.1 w).2 a)⟩
      · simp only [Function.update_of_ne hw]
        exact hs.1 w
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact mem_update_cons.2 (Or.inr ⟨rfl, rfl⟩)
      · exact mem_update_cons.2 (Or.inl (hs.2.2.2 p hp))
    · dsimp only
      rw [credit_addToken ht hx h, growth_addToken hx]
      omega

/-- **Charged folds.** If every step has amortized charge `k`, a fold over `xs` has amortized
charge `xs.length * (k + 1)`. -/
private theorem amort_fold {T V X : Type*} [DecidableEq T] {A : Finset T} {B : Finset V}
    (step : SolverState T V → X → CubicCost.Execution T V) (k : ℕ) :
    ∀ xs : List X, (∀ s a, a ∈ xs → CostInv A B s → Amort A B s 0 (step s a) k) →
      ∀ s c, CostInv A B s → Amort A B s c (CubicCost.fold step (s, c) xs) (xs.length * (k + 1))
  | [], _, s, c, hs => ⟨hs, by simp [CubicCost.fold]⟩
  | a :: xs, hstep, s, c, hs => by
    obtain ⟨h₁, h₂⟩ := hstep s a List.mem_cons_self hs
    obtain ⟨h₃, h₄⟩ := amort_fold step k xs
      (fun s' b hb => hstep s' b (List.mem_cons_of_mem a hb)) (step s a).1
      (c + 1 + (step s a).2) h₁
    have e : CubicCost.fold step (s, c) (a :: xs) =
        CubicCost.fold step ((step s a).1, c + 1 + (step s a).2) xs := rfl
    rw [e]
    refine ⟨h₃, ?_⟩
    rw [List.length_cons, add_mul, one_mul]
    omega

/-- **Charged edge insertion.** Its amortized charge is `2`: a new edge is paid by the growth,
including the insertion of the tokens of its source. -/
private theorem amort_addEdge {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} {s : SolverState T V} {x y : V} (hs : CostInv A B s) (hx : x ∈ B)
    (hy : y ∈ B) : Amort A B s 0 (CubicCost.addEdge s x y) 2 := by
  unfold CubicCost.addEdge
  split_ifs with h
  · have hs' : CostInv A B { s with succ := Function.update s.succ x (y :: s.succ x) } := by
      refine ⟨hs.1, fun w => ?_, hs.2.2.1, hs.2.2.2⟩
      by_cases hw : w = x
      · subst hw
        simp only [Function.update_self]
        exact ⟨List.nodup_cons.2 ⟨h.2, (hs.2.1 w).1⟩, fun z hz =>
          (List.mem_cons.1 hz).elim (fun e => e ▸ hy) ((hs.2.1 w).2 z)⟩
      · simp only [Function.update_of_ne hw]
        exact hs.2.1 w
    obtain ⟨h₁, h₂⟩ := amort_fold (fun s t => CubicCost.addToken s t y) 1 (s.sol x)
      (fun s' t ht hs'' => amort_addToken hs'' ((hs.1 x).2 t ht) hy) _ 4 hs'
    refine ⟨h₁, ?_⟩
    have hc : credit A B { s with succ := Function.update s.succ x (y :: s.succ x) } =
        credit A B s := rfl
    rw [growth_addSucc hx, hc] at h₂
    have hl := sol_length_le hs x
    omega
  · exact ⟨hs, by dsimp only; omega⟩

/-- **Charged propagation step.** Its amortized charge is at most
`2 + 3 * (s.cond x t).length + 2 * B.card`: three for each registered pair of `(t, x)` and two
for each successor of `x`. -/
private theorem amort_propagateStep {T V : Type*} [DecidableEq T] [DecidableEq V]
    {A : Finset T} {B : Finset V} {s : SolverState T V} {t : T} {x : V} (hs : CostInv A B s)
    (ht : t ∈ A) :
    Amort A B s 0 (CubicCost.propagateStep s t x) (2 + 3 * (s.cond x t).length + 2 * B.card) := by
  obtain ⟨h₁, h₂⟩ := amort_fold (fun s p => CubicCost.addEdge s p.1 p.2) 2 (s.cond x t)
    (fun s' p hp hs' => amort_addEdge hs' (hs.2.2.1 x t p hp).1 (hs.2.2.1 x t p hp).2) s 2 hs
  have e : CubicCost.propagateStep s t x =
      CubicCost.fold (fun s y => CubicCost.addToken s t y)
        (CubicCost.fold (fun s p => CubicCost.addEdge s p.1 p.2) (s, 2) (s.cond x t))
        ((CubicCost.fold (fun s p => CubicCost.addEdge s p.1 p.2) (s, 2) (s.cond x t)).1.succ x) :=
    rfl
  rw [e]
  generalize CubicCost.fold (fun s p => CubicCost.addEdge s p.1 p.2) (s, 2) (s.cond x t) = r
    at h₁ h₂ ⊢
  obtain ⟨s₁, c₁⟩ := r
  dsimp only at h₁ h₂ ⊢
  obtain ⟨h₃, h₄⟩ := amort_fold (fun s y => CubicCost.addToken s t y) 1 (s₁.succ x)
    (fun s' y hy hs' => amort_addToken hs' ht ((h₁.2.1 x).2 y hy)) s₁ c₁ h₁
  have hl := succ_length_le h₁ x
  exact ⟨h₃, by omega⟩

/-- **Charged propagation.** Its amortized charge is `1`, for the final test. -/
private theorem amort_propagate {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} (n : ℕ) : ∀ (s : SolverState T V) (c : ℕ), CostInv A B s →
      Amort A B s c (CubicCost.propagate n (s, c)) 1 := by
  induction n with
  | zero =>
    intro s c hs
    have e : CubicCost.propagate 0 (s, c) = (s, c + 1) := rfl
    rw [e]
    exact ⟨hs, by dsimp only; omega⟩
  | succ n ih =>
    rintro ⟨sol, succ, cond, _ | ⟨⟨t, x⟩, w⟩⟩ c hs
    · have e : CubicCost.propagate (n + 1) (⟨sol, succ, cond, []⟩, c) =
          (⟨sol, succ, cond, []⟩, c + 1) := rfl
      rw [e]
      exact ⟨hs, by dsimp only; omega⟩
    · rw [propagate_succ_cons]
      have hs₀ : CostInv A B ⟨sol, succ, cond, w⟩ :=
        ⟨hs.1, hs.2.1, hs.2.2.1, fun p hp => hs.2.2.2 p (List.mem_cons_of_mem _ hp)⟩
      have ht : t ∈ A := (hs.1 x).2 t (hs.2.2.2 (t, x) List.mem_cons_self)
      obtain ⟨h₁, h₂⟩ := amort_propagateStep (x := x) hs₀ ht
      obtain ⟨h₃, h₄⟩ := ih _ (c + 3 + (CubicCost.propagateStep ⟨sol, succ, cond, w⟩ t x).2) h₁
      have hc := credit_pop (A := A) (B := B) sol succ cond t x w
      have hg : growth A B ⟨sol, succ, cond, (t, x) :: w⟩ = growth A B ⟨sol, succ, cond, w⟩ :=
        rfl
      dsimp only at h₂
      exact ⟨h₃, by omega⟩

/-- **Charged processing of a membership constraint.** Its amortized charge is at most `9`. -/
private theorem amort_process_mem {T V : Type*} [DecidableEq T] [DecidableEq V] {A : Finset T}
    {B : Finset V} (n : ℕ) {s : SolverState T V} {t : T} {x : V} (hs : CostInv A B s)
    (ht : t ∈ A) (hx : x ∈ B) : Amort A B s 0 (CubicCost.process n s (.mem t x)) 9 := by
  have e : CubicCost.process n s (.mem t x) = CubicCost.propagate n
      ((CubicCost.addToken s t x).1, (CubicCost.addToken s t x).2 + 1) := rfl
  rw [e]
  obtain ⟨h₁, h₂⟩ := amort_addToken hs ht hx
  obtain ⟨h₃, h₄⟩ := amort_propagate n _ ((CubicCost.addToken s t x).2 + 1) h₁
  exact ⟨h₃, by omega⟩

/-- **Charged processing of a conditional constraint.** Its amortized charge is at most `9`. -/
private theorem amort_process_cond {T V : Type*} [DecidableEq T] [DecidableEq V]
    {A : Finset T} {B : Finset V} (n : ℕ) {s : SolverState T V} {t : T} {x y z : V}
    (hs : CostInv A B s) (ht : t ∈ A) (hx : x ∈ B) (hy : y ∈ B) (hz : z ∈ B) :
    Amort A B s 0 (CubicCost.process n s (.cond t x y z)) 9 := by
  by_cases h : t ∈ s.sol x
  · have e : CubicCost.process n s (.cond t x y z) = CubicCost.propagate n
        ((CubicCost.addEdge s y z).1, (CubicCost.addEdge s y z).2 + 2) := by
      simp only [CubicCost.process, h, ↓reduceIte]
    rw [e]
    obtain ⟨h₁, h₂⟩ := amort_addEdge hs hy hz
    obtain ⟨h₃, h₄⟩ := amort_propagate n _ ((CubicCost.addEdge s y z).2 + 2) h₁
    exact ⟨h₃, by omega⟩
  · have e : CubicCost.process n s (.cond t x y z) = ({ s with cond := (Function.update s.cond x
        (Function.update (s.cond x) t ((y, z) :: s.cond x t))) }, 6) := by
      simp only [CubicCost.process, h, ↓reduceIte]
    rw [e]
    refine ⟨⟨hs.1, hs.2.1, fun w t' p hp => ?_, hs.2.2.2⟩, ?_⟩
    · rcases mem_update_update.1 hp with hp | ⟨-, -, rfl⟩
      · exact hs.2.2.1 w t' p hp
      · exact ⟨hy, hz⟩
    · have hg : growth A B { s with cond := (Function.update s.cond x
          (Function.update (s.cond x) t ((y, z) :: s.cond x t))) } = growth A B s := rfl
      dsimp only
      rw [credit_addCond hs.2.2.2 ht hx h, hg]
      omega

/-- **The charge of the run.** On an input of length `m` with `t` tokens and `v` variables, the
charged solver charges at most `12 * (m + (t + 1) * (v + 1) ^ 2)`. -/
private theorem charge_run_le {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) :
    (CubicCost.run cs).2 ≤ 12 * (cs.length + ((CubicCost.tokens cs).card + 1) *
      ((CubicCost.vars cs).card + 1) ^ 2) := by
  set A := CubicCost.tokens cs
  set B := CubicCost.vars cs
  have hv : ∀ c ∈ cs, ∀ w ∈ c.vars, w ∈ B := fun c hc w hw =>
    List.mem_toFinset.2 (List.mem_flatMap.2 ⟨c, hc, hw⟩)
  have hstep : ∀ s c, c ∈ cs → CostInv A B s →
      Amort A B s 0 (CubicCost.process (fuel cs) s c) 9 := by
    intro s c hc hs
    cases c with
    | mem t x =>
      exact amort_process_mem _ hs (List.mem_toFinset.2 (List.mem_map.2 ⟨_, hc, rfl⟩))
        (hv _ hc x (by simp [Constraint.vars]))
    | cond t x y z =>
      exact amort_process_cond _ hs (List.mem_toFinset.2 (List.mem_map.2 ⟨_, hc, rfl⟩))
        (hv _ hc x (by simp [Constraint.vars])) (hv _ hc y (by simp [Constraint.vars]))
        (hv _ hc z (by simp [Constraint.vars]))
  set c₀ := 1 + B.card * B.card + 2 * A.card * B.card + B.card with hc₀
  obtain ⟨h₁, h₂⟩ := amort_fold (CubicCost.process (fuel cs)) 9 cs hstep SolverState.init c₀
    (costInv_init A B)
  have hrun : (CubicCost.run cs).2 =
      (CubicCost.fold (CubicCost.process (fuel cs)) (SolverState.init, c₀) cs).2 + B.card +
        ∑ x ∈ B, ((CubicCost.fold (CubicCost.process (fuel cs)) (SolverState.init, c₀) cs).1.sol
          x).length :=
    rfl
  generalize CubicCost.fold (CubicCost.process (fuel cs)) (SolverState.init, c₀) cs = F
    at h₁ h₂ hrun
  rw [hrun]
  rw [credit_init, growth_init] at h₂
  have hS : ∑ x ∈ B, (F.1.sol x).length ≤ B.card * A.card := by
    simpa using Finset.sum_le_card_nsmul B (fun x => (F.1.sol x).length) A.card
      fun x _ => sol_length_le h₁ x
  have hE : ∑ x ∈ B, (F.1.succ x).length ≤ B.card * B.card := by
    simpa using Finset.sum_le_card_nsmul B (fun x => (F.1.succ x).length) B.card
      fun x _ => succ_length_le h₁ x
  have hg : growth A B F.1 = (9 + 2 * B.card) * ∑ x ∈ B, (F.1.sol x).length +
      (2 + 2 * A.card) * ∑ x ∈ B, (F.1.succ x).length := rfl
  rw [hg] at h₂
  nlinarith [Nat.mul_le_mul_left (9 + 2 * B.card) hS, Nat.mul_le_mul_left (2 + 2 * A.card) hE,
    Nat.zero_le (A.card * B.card ^ 2), Nat.zero_le (A.card * B.card), Nat.zero_le (B.card ^ 2),
    Nat.zero_le (credit A B F.1)]

/-! ### The size of the closure-analysis constraints -/

/-- **The binder variable of an abstraction.** The constraint variable of the bound name of an
abstraction, and the variable of the node otherwise. -/
private def binderTok {Var Lab : Type*} : Tm Var Lab → Tok Var Lab
  | .lam x _ _ => .var x
  | e => e.tok

/-- **Subterms of an application.** Its function and argument are subterms. -/
private theorem subterms_of_app {Var Lab : Type*} {P e₁ e₂ : Tm Var Lab} {l : Lab}
    (h : Tm.app e₁ e₂ l ∈ P.subterms) : e₁ ∈ P.subterms ∧ e₂ ∈ P.subterms :=
  ⟨Tm.subterms_trans h (by simp [Tm.subterms, Tm.mem_subterms_self]),
    Tm.subterms_trans h (by simp [Tm.subterms, Tm.mem_subterms_self])⟩

/-- **The body of an abstraction.** It is a subterm. -/
private theorem subterms_of_lam {Var Lab : Type*} {P b : Tm Var Lab} {x : Var} {l : Lab}
    (h : Tm.lam x b l ∈ P.subterms) : b ∈ P.subterms :=
  Tm.subterms_trans h (by simp [Tm.subterms, Tm.mem_subterms_self])

/-- **The number of constraints.** A program with `n` nodes has at most `n * (2 * n)`
closure-analysis constraints. -/
private theorem length_constraints_le {Var Lab : Type*} (P : Tm Var Lab) :
    (constraints P).length ≤ P.subterms.length * (2 * P.subterms.length) := by
  have hn : 1 ≤ P.subterms.length := List.length_pos_of_mem (Tm.mem_subterms_self P)
  rw [constraints, List.length_flatMap]
  refine (List.sum_le_length_nsmul _ (2 * P.subterms.length) fun k hk => ?_).trans (by simp)
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 hk
  cases e with
  | var y l => simp
  | lam y b l =>
    simp only [List.length_cons, List.length_nil, zero_add]
    omega
  | app e₁ e₂ l =>
    simp only [List.length_flatMap]
    refine (List.sum_le_length_nsmul _ 2 fun k hk => ?_).trans
      (by simp only [List.length_map, nsmul_eq_mul, Nat.cast_id]; omega)
    obtain ⟨f, -, rfl⟩ := List.mem_map.1 hk
    cases f <;> simp

/-- **The number of tokens.** The tokens of the constraints of a program are labels of its
nodes. -/
private theorem card_tokens_constraints_le {Var Lab : Type*} [DecidableEq Lab]
    (P : Tm Var Lab) : (CubicCost.tokens (constraints P)).card ≤ P.subterms.length := by
  refine (Finset.card_le_card (t := (P.subterms.map Tm.label).toFinset) fun l hl => ?_).trans
    ((List.toFinset_card_le _).trans (by simp))
  rw [CubicCost.tokens, List.mem_toFinset, List.mem_map] at hl
  obtain ⟨c, hc, rfl⟩ := hl
  rw [List.mem_toFinset, List.mem_map]
  rcases mem_constraints_iff.1 hc with ⟨x, b, l, he, rfl⟩ | ⟨e₁, e₂, l, x, b, l', -, hf, rfl | rfl⟩
  · exact ⟨_, he, rfl⟩
  · exact ⟨_, hf, rfl⟩
  · exact ⟨_, hf, rfl⟩

/-- **The number of variables.** The variables of the constraints of a program are variables
of its nodes or of its binders. -/
private theorem card_vars_constraints_le {Var Lab : Type*} [DecidableEq Var] [DecidableEq Lab]
    (P : Tm Var Lab) : (CubicCost.vars (constraints P)).card ≤ 2 * P.subterms.length := by
  refine (Finset.card_le_card
    (t := (P.subterms.map Tm.tok ++ P.subterms.map binderTok).toFinset) fun w hw => ?_).trans
    ((List.toFinset_card_le _).trans (by simp only [List.length_append, List.length_map]; omega))
  rw [CubicCost.vars, List.mem_toFinset, List.mem_flatMap] at hw
  obtain ⟨c, hc, hw⟩ := hw
  rw [List.mem_toFinset, List.mem_append, List.mem_map, List.mem_map]
  rcases mem_constraints_iff.1 hc with ⟨x, b, l, he, rfl⟩ | ⟨e₁, e₂, l, x, b, l', he, hf, rfl | rfl⟩
  · simp only [Constraint.vars, List.mem_singleton] at hw
    subst hw
    exact Or.inl ⟨_, he, rfl⟩
  · simp only [Constraint.vars, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl ⟨e₁, (subterms_of_app he).1, rfl⟩
    · exact Or.inl ⟨e₂, (subterms_of_app he).2, rfl⟩
    · exact Or.inr ⟨_, hf, rfl⟩
  · simp only [Constraint.vars, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact Or.inl ⟨e₁, (subterms_of_app he).1, rfl⟩
    · exact Or.inl ⟨b, subterms_of_lam hf, rfl⟩
    · exact Or.inl ⟨_, he, rfl⟩

/-! ### The theorem -/

/-- **Solutions are closed under intersections.** The pointwise intersection of any set of
solutions is a solution (Møller and Schwartzbach, Exercise 10.2). -/
private theorem isSolution_sInter {T V : Type*} (cs : List (Constraint T V))
    (S : Set (V → Set T)) (hS : ∀ σ ∈ S, IsSolution cs σ) :
    IsSolution cs (fun x => ⋂₀ ((fun σ => σ x) '' S)) := by
  intro c hc
  cases c with
  | mem t x =>
    change t ∈ ⋂₀ ((fun σ => σ x) '' S)
    rw [Set.mem_sInter, Set.forall_mem_image]
    exact fun σ hσ => hS σ hσ _ hc
  | cond t x y z =>
    change t ∈ ⋂₀ ((fun σ => σ x) '' S) → ⋂₀ ((fun σ => σ y) '' S) ⊆ ⋂₀ ((fun σ => σ z) '' S)
    intro ht u hu
    rw [Set.mem_sInter, Set.forall_mem_image] at ht hu ⊢
    exact fun σ hσ => hS σ hσ _ hc (ht hσ) (hu hσ)

/-- **The least solution is least** among the solutions. -/
private theorem isLeast_leastSolution {T V : Type*} (cs : List (Constraint T V)) :
    IsLeast {σ | IsSolution cs σ} (leastSolution cs) :=
  ⟨isSolution_leastSolution cs, fun _ hσ => leastSolution_le hσ⟩

/-- **The charged run returns the least solution.** -/
private theorem sol_run {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) :
    (fun x => {t | t ∈ (CubicCost.run cs).1.sol x}) = leastSolution cs :=
  funext fun x => by
    rw [fst_run]
    exact solve_spec cs x

/-- **The charged run ends with an empty work-list.** -/
private theorem work_run {T V : Type*} [DecidableEq T] [DecidableEq V]
    (cs : List (Constraint T V)) : (CubicCost.run cs).1.work = [] := by
  rw [fst_run]
  simpa using work_run_take_eq_nil cs cs.length

/-- **Closure analysis and the cubic algorithm, for every labelled program.** There is a positive
natural number `C` such that the following hold.

For decidable tokens `T` and variables `V` and every list `cs` of constraints of the forms
`t ∈ x` and `t ∈ x ⟹ y ⊆ z`, the pointwise intersection of any set of solutions of `cs` is a
solution (the empty set gives the assignment `fun _ => Set.univ`), and `cs` has exactly one least
solution. The charged solver `CubicCost.run cs` computes the state `SolverState.run (fuel cs) cs`,
whose work-list is empty and whose solution lists enumerate `leastSolution cs`, which is that
least solution. Its charge is at most `C * (m + (t + 1) * (v + 1) ^ 2)`, where `m` is the length
of `cs` and `t` and `v` are the numbers of tokens and of variables that `cs` mentions.

For decidable names `Var` and labels `Lab` and every labelled term `P`, whatever its labels and
binders, write `e.tok` for the constraint variable of a node `e`. An assignment `σ` solves
`constraints P` if and only if `l ∈ σ (node l)` for every abstraction `lam x b l` of `P`, and
`σ e₂.tok ⊆ σ (var x)` and `σ b.tok ⊆ σ (node l)` whenever `app e₁ e₂ l` and `lam x b l'` are
subterms of `P` and `l' ∈ σ e₁.tok`. The solution lists of `CubicCost.run (constraints P)`
enumerate the least solution of `constraints P`, which is `leastSolution (constraints P)`, and the
charge of that run is at most `C * n ^ 3`, where `n = P.subterms.length` is the number of nodes
of `P`.

The charge is that of `CubicCost`: unit costs with constant-time indexed membership tables and
updates, including initialization and the final enumeration. The source assumes that all bound
variables are distinct and bounds the running time by `O(n³)` for programs of size `n`; the
explicit bound for every list of constraints, the clauses for programs with repeated labels or
binders, and the clause about `SolverState.run` are derived here.

Source: [A. Møller and M. I. Schwartzbach, *Static Program Analysis* (§10.1, §10.2 and
Exercise 10.2)][moller2026spa]. -/
theorem closureAnalysis_cubic' :
    ∃ C : ℕ, 0 < C ∧
      (∀ {T V : Type*} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V)),
        (∀ S : Set (V → Set T), (∀ σ ∈ S, IsSolution cs σ) →
          IsSolution cs (fun x => ⋂₀ ((fun σ => σ x) '' S))) ∧
        (∃! σ : V → Set T, IsLeast {σ | IsSolution cs σ} σ) ∧
        (CubicCost.run cs).1 = SolverState.run (fuel cs) cs ∧
        (CubicCost.run cs).1.work = [] ∧
        (∀ x, {t | t ∈ (CubicCost.run cs).1.sol x} = leastSolution cs x) ∧
        IsLeast {σ | IsSolution cs σ} (fun x => {t | t ∈ (CubicCost.run cs).1.sol x}) ∧
        (CubicCost.run cs).2 ≤
          C * (cs.length + ((CubicCost.tokens cs).card + 1) *
            ((CubicCost.vars cs).card + 1) ^ 2)) ∧
      (∀ {Var Lab : Type*} [DecidableEq Var] [DecidableEq Lab] (P : Tm Var Lab),
        (∀ σ : Tok Var Lab → Set Lab, IsSolution (constraints P) σ ↔
          (∀ x b l, Tm.lam x b l ∈ P.subterms → l ∈ σ (.node l)) ∧
          (∀ e₁ e₂ l x b l', Tm.app e₁ e₂ l ∈ P.subterms →
            Tm.lam x b l' ∈ P.subterms → l' ∈ σ e₁.tok →
            σ e₂.tok ⊆ σ (.var x) ∧ σ b.tok ⊆ σ (.node l))) ∧
        IsLeast {σ | IsSolution (constraints P) σ}
          (fun x => {l | l ∈ (CubicCost.run (constraints P)).1.sol x}) ∧
        (∀ x, {l | l ∈ (CubicCost.run (constraints P)).1.sol x} =
          leastSolution (constraints P) x) ∧
        (CubicCost.run (constraints P)).2 ≤ C * P.subterms.length ^ 3) := by
  refine ⟨240, by norm_num, fun cs => ?_, fun P => ?_⟩
  · refine ⟨isSolution_sInter cs, ⟨leastSolution cs, isLeast_leastSolution cs,
      fun σ hσ => hσ.unique (isLeast_leastSolution cs)⟩, fst_run cs, work_run cs,
      congrFun (sol_run cs), sol_run cs ▸ isLeast_leastSolution cs,
      (charge_run_le cs).trans (Nat.mul_le_mul_right _ (by norm_num))⟩
  · refine ⟨fun σ => ⟨fun h => ⟨fun x b l hl => ?_, fun e₁ e₂ l x b l' ha hl hm => ?_⟩,
      fun ⟨h₁, h₂⟩ c hc => ?_⟩, sol_run (constraints P) ▸ isLeast_leastSolution (constraints P),
      congrFun (sol_run (constraints P)), (charge_run_le (constraints P)).trans ?_⟩
    · exact h _ (mem_constraints_iff.2 (Or.inl ⟨x, b, l, hl, rfl⟩))
    · exact ⟨h _ (mem_constraints_iff.2 (Or.inr ⟨e₁, e₂, l, x, b, l', ha, hl, Or.inl rfl⟩)) hm,
        h _ (mem_constraints_iff.2 (Or.inr ⟨e₁, e₂, l, x, b, l', ha, hl, Or.inr rfl⟩)) hm⟩
    · rcases mem_constraints_iff.1 hc with
        ⟨x, b, l, hl, rfl⟩ | ⟨e₁, e₂, l, x, b, l', ha, hl, rfl | rfl⟩
      · exact h₁ x b l hl
      · exact fun hm => (h₂ e₁ e₂ l x b l' ha hl hm).1
      · exact fun hm => (h₂ e₁ e₂ l x b l' ha hl hm).2
    · have hn : 1 ≤ P.subterms.length := List.length_pos_of_mem (Tm.mem_subterms_self P)
      have hm := length_constraints_le P
      have hk : ((CubicCost.tokens (constraints P)).card + 1) *
          ((CubicCost.vars (constraints P)).card + 1) ^ 2 ≤
          (P.subterms.length + 1) * (2 * P.subterms.length + 1) ^ 2 :=
        Nat.mul_le_mul (by have := card_tokens_constraints_le P; omega)
          (Nat.pow_le_pow_left (by have := card_vars_constraints_le P; omega) 2)
      have h₁ : P.subterms.length ≤ P.subterms.length ^ 2 := by nlinarith
      have h₂ : P.subterms.length ^ 2 ≤ P.subterms.length ^ 3 := by nlinarith
      nlinarith

/-- **Closure analysis and the cubic algorithm.** Solutions of finite membership and conditional
inclusion constraints are closed under arbitrary pointwise intersections and have a unique
least solution. The charged graph-and-pending-constraints solver refines `SolverState.run`
(derived here),
finishes with no pending propagation work and returns that least solution. There is a uniform
constant bounding its indexed unit-cost charge by
`C * (m + (t + 1) * (v + 1)^2)`, including input processing and initialization, where `m` is
input length and `t,v` count the tokens and variables mentioned in it
(derived here: the source states only `O(n^3)` for programs of size `n`). Keeping `m` explicit
accounts for repeated constraints. Thus linear token/variable counts and at most quadratic
input length give cubic time, as for program-generated closure constraints.

For every untyped program with distinct binders, distinct node labels identify syntax nodes;
no closedness assumption is imposed. Its constraints are exactly abstraction-token membership
and the two conditional inclusions for argument and body-result flow. The same solver returns
their least solution with charge at most `C * n^3`, where `n = P.subterms.length`. Labelled
syntax is only a representation of the source's syntax tree. `CubicCost` uses constant-time
indexed membership tables and updates, not the execution time of Lean's functional lists.

Source: A. Møller and M. I. Schwartzbach, *Static Program Analysis*, Aarhus University,
§10.1 (closure analysis) and §10.2 (the cubic algorithm and Exercise 10.2),
https://cs.au.dk/~amoeller/spa/. -/
theorem closureAnalysis_cubic :
    ∃ C : ℕ, 0 < C ∧
      (∀ {T V : Type*} [DecidableEq T] [DecidableEq V] (cs : List (Constraint T V)),
        (∀ S : Set (V → Set T), (∀ σ ∈ S, IsSolution cs σ) →
          IsSolution cs (fun x => ⋂₀ ((fun σ => σ x) '' S))) ∧
        (∃! σ : V → Set T, IsLeast {σ | IsSolution cs σ} σ) ∧
        (CubicCost.run cs).1 = SolverState.run (fuel cs) cs ∧
        (CubicCost.run cs).1.work = [] ∧
        (∀ x, {t | t ∈ (CubicCost.run cs).1.sol x} = leastSolution cs x) ∧
        IsLeast {σ | IsSolution cs σ} (fun x => {t | t ∈ (CubicCost.run cs).1.sol x}) ∧
        (CubicCost.run cs).2 ≤
          C * (cs.length + ((CubicCost.tokens cs).card + 1) *
            ((CubicCost.vars cs).card + 1) ^ 2)) ∧
      (∀ {Var Lab : Type*} [DecidableEq Var] [DecidableEq Lab] (P : Tm Var Lab),
        P.WellLabelled → P.UniqueBinders →
        (∀ σ : Tok Var Lab → Set Lab, IsSolution (constraints P) σ ↔
          (∀ x b l, Tm.lam x b l ∈ P.subterms → l ∈ σ (.node l)) ∧
          (∀ e₁ e₂ l x b l', Tm.app e₁ e₂ l ∈ P.subterms →
            Tm.lam x b l' ∈ P.subterms → l' ∈ σ e₁.tok →
            σ e₂.tok ⊆ σ (.var x) ∧ σ b.tok ⊆ σ (.node l))) ∧
        IsLeast {σ | IsSolution (constraints P) σ}
          (fun x => {l | l ∈ (CubicCost.run (constraints P)).1.sol x}) ∧
        (∀ x, {l | l ∈ (CubicCost.run (constraints P)).1.sol x} =
          leastSolution (constraints P) x) ∧
        (CubicCost.run (constraints P)).2 ≤ C * P.subterms.length ^ 3) :=
  -- The proof needs neither `P.WellLabelled` nor `P.UniqueBinders`: see `closureAnalysis_cubic'`.
  closureAnalysis_cubic'.imp fun _ ⟨hC, h₁, h₂⟩ => ⟨hC, h₁, fun P _ _ => h₂ P⟩

end Cslib.Languages.LambdaCalculus.ZeroCFA
