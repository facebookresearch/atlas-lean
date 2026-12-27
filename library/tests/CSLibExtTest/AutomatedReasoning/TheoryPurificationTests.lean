/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.TheoryPurification
import CSLibExt.AutomatedReasoning.TheoryPurificationSeparateForm
meta import CSLibExt.AutomatedReasoning.TheoryPurification

/-!
# First-order theory purification regressions

Check the exact output blocks of the executable transformation, and use the projected
semantics in both directions in a concrete structure.
-/

namespace CSLibExtTest.AutomatedReasoning.TheoryPurification

open FirstOrder FirstOrder.Language
open Cslib.AutomatedReasoning.TheoryPurification

private abbrev lang : Language where
  Functions _ := Bool
  Relations _ := Bool

-- Tag functions and predicates separately, even when their Boolean names agree.
private def owner : lang.Symbols → Bool
  | .inl ⟨_, f⟩ => f
  | .inr ⟨_, R⟩ => !R

private def k {α : Type} (b : Bool) : lang.Term α := .func b Fin.elim0
private def f {α : Type} (b : Bool) (t : lang.Term α) : lang.Term α := .func b ![t]
private def fv (p : List ℕ) : lang.Term (ℕ ⊕ List ℕ) := .var (.inr p)
private def ov (n : ℕ) : lang.Term (ℕ ⊕ List ℕ) := .var (.inl n)

private inductive TermShape where
  | var (x : ℕ ⊕ List ℕ)
  | func (b : Bool) (args : List TermShape)
  deriving BEq

private def termShape : lang.Term (ℕ ⊕ List ℕ) → TermShape
  | .var x => .var x
  | .func b args => .func b (List.ofFn fun i ↦ termShape (args i))

private inductive LitShape where
  | eq (sign : Bool) (t u : TermShape)
  | rel (sign b : Bool) (args : List TermShape)
  deriving BEq

private def litShape : Literal lang (ℕ ⊕ List ℕ) → LitShape
  | .equal b t u => .eq b (termShape t) (termShape u)
  | .rel b R args => .rel b R (List.ofFn fun i ↦ termShape (args i))

private def block (input : List (Literal lang ℕ)) (i : Bool) :=
  (purify owner false input i).map litShape

-- ¬R(f₁(f₀(c₁)), f₀(x₀)): R belongs to block 0 and its second argument is already pure.
-- The path [0,0] names the alien first argument. The next two addresses name the nested
-- alien terms at successive ownership changes. The negation appears only at the predicate.
private def nested : Literal lang ℕ :=
  .rel false true ![f true (f false (k true)), f false (.var 0)]

#guard block [nested] false ==
  ([.rel false true [
      .var (.inr [0, 0]),
      .func false [.var (.inl 0)]
    ],
    .eq true (.var (.inr [0, 0, 0])) (.func false [.var (.inr [0, 0, 0, 0])])] : List LitShape)

#guard block [nested] true ==
  ([.eq true (.var (.inr [0, 0])) (.func true [.var (.inr [0, 0, 0])]),
    .eq true (.var (.inr [0, 0, 0, 0])) (.func true [])] : List LitShape)

private def eqn (b : Bool) : Literal lang ℕ := .equal b (k false) (k true)

-- Positive equality shares the name of the left side. The following disequality uses
-- two different fresh names, distinct from the preceding literal's name.
#guard block [eqn true, eqn false] false ==
  ([.eq true (.var (.inr [0, 0])) (.func false []),
    .eq true (.var (.inr [1, 0])) (.func false []),
    .eq false (.var (.inr [1, 0])) (.var (.inr [1, 1]))] : List LitShape)

#guard block [eqn true, eqn false] true ==
  ([.eq true (.var (.inr [0, 0])) (.func true []),
    .eq true (.var (.inr [1, 1])) (.func true [])] : List LitShape)

-- An equality with a variable keeps its polarity without allocating a name for either root.
private def varNe : Literal lang ℕ := .equal false (.var 0) (k true)

#guard block [varNe] false == []
#guard block [varNe] true ==
  ([.eq false (.var (.inl 0)) (.func true [])] : List LitShape)

private def vars : List (Literal lang ℕ) := [.equal true (.var 0) (.var 1)]

#guard block vars false == ([.eq true (.var (.inl 0)) (.var (.inl 1))] : List LitShape)
#guard block vars true == []
#guard block [] false == []
#guard block [] true == []

private instance : lang.Structure Bool where
  funMap b _ := b
  RelMap _ _ := False

private def ρ : ℕ → Bool := fun _ ↦ false
private def w (p : List ℕ) : Bool := p == [0, 1]

private theorem realize_k (b : Bool) : (k b).realize ρ = b := by
  exact Term.realize_func (L := lang) ρ b Fin.elim0

-- The original disequality is true, and one assignment must realize every block.
example : ∃ w' : List ℕ → Bool, ∀ i, ∀ l ∈ purify owner false [eqn false] i,
    l.toFormula.Realize (Sum.elim ρ w') := by
  apply (realize_purify_iff owner false [eqn false] ρ).mp
  intro l hl
  have he : l = eqn false := List.mem_singleton.mp hl
  subst l
  change (Literal.equal false (k false) (k true)).toFormula.Realize ρ
  simp only [Literal.toFormula, Bool.false_eq_true, ↓reduceIte, Formula.realize_not,
    Formula.realize_equal, realize_k, Bool.false_eq_true, not_false_eq_true]

-- In contrast, the positive equality is false, so no shared witness solves both blocks.
example : ¬ ∃ w' : List ℕ → Bool, ∀ i, ∀ l ∈ purify owner false [eqn true] i,
    l.toFormula.Realize (Sum.elim ρ w') := by
  intro h
  have hl := (realize_purify_iff owner false [eqn true] ρ).mpr h (eqn true) (by simp)
  change (Literal.equal true (k false) (k true)).toFormula.Realize ρ at hl
  exact Bool.false_ne_true (by simpa only [Literal.toFormula, ↓reduceIte,
    Formula.realize_equal, realize_k] using hl)

example : (fv [0, 1]).realize (Sum.elim ρ w) = true ∧
    (ov 1).realize (Sum.elim ρ w) = false := by decide


private theorem realize_k_at (v : ℕ → Bool) (b : Bool) : (k b).realize v = b := by
  exact Term.realize_func (L := lang) v b Fin.elim0

-- The separate form of the true disequality is satisfiable as a formula of its own.
example : ∃ ρ' : ℕ ⊕ List ℕ → Bool, ∀ i, ∀ l ∈ purify owner false [eqn false] i,
    l.toFormula.Realize ρ' := by
  refine (purify_separate_form (M := Bool) owner false [eqn false]).2.2.mp ⟨ρ, ?_⟩
  intro l hl
  have he : l = eqn false := List.mem_singleton.mp hl
  subst l
  change (Literal.equal false (k false) (k true)).toFormula.Realize ρ
  simp only [Literal.toFormula, Bool.false_eq_true, ↓reduceIte, Formula.realize_not,
    Formula.realize_equal, realize_k, not_false_eq_true]

-- The equality between the two constants fails under every assignment, so its separate form
-- is unsatisfiable.
example : ¬ ∃ ρ' : ℕ ⊕ List ℕ → Bool, ∀ i, ∀ l ∈ purify owner false [eqn true] i,
    l.toFormula.Realize ρ' := by
  intro h
  obtain ⟨v, hv⟩ := (purify_separate_form (M := Bool) owner false [eqn true]).2.2.mpr h
  have hl := hv (eqn true) (by simp)
  change (Literal.equal true (k false) (k true)).toFormula.Realize v at hl
  exact Bool.false_ne_true (by simpa only [Literal.toFormula, ↓reduceIte,
    Formula.realize_equal, realize_k_at] using hl)

-- Each block of the nested literal uses only its own component's symbols.
example {l : Literal lang (ℕ ⊕ List ℕ)} (hl : l ∈ purify owner false [nested] true)
    {s : lang.Symbols} (hs : s ∈ Cslib.Logic.FOL.formulaSymbols l.toFormula) :
    owner s = true :=
  (purify_separate_form (M := Bool) owner false [nested]).1 true l hl s hs

end CSLibExtTest.AutomatedReasoning.TheoryPurification
