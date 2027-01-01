/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Automata.Tree.TopDown

/-! # Constants, branching and missing rules in top-down tree automata -/

namespace CSLibExtTest.Computability.Automata.Tree.TopDown

open FirstOrder Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

-- One constant and one binary symbol.
private abbrev L : Language where
  Functions n := {_u : Unit // n = 0 ∨ n = 2}
  Relations _ := Empty

private instance finiteSymbols : Finite (Symbol L) := by
  apply finite_ranked_symbols_of_arity_lt L 3
  intro n f
  rcases f.property with h | h <;> omega

private def a : L.Functions 0 := ⟨(), Or.inl rfl⟩
private def fork : L.Functions 2 := ⟨(), Or.inr rfl⟩
private def leaf : L.Term Empty := .func a Fin.elim0
private def tree : L.Term Empty := .func fork fun _ => leaf

-- Either state can finish at the constant. Only true can start a fork.
private def A : TopDownTreeAutomaton L Bool where
  initial := {true}
  step {n} q _ qs := (n = 0 ∨ q = true) ∧ ∀ i, qs i = false

private theorem finish (q : Bool) : A.Rewrites q leaf :=
  .func (qs := Fin.elim0) ⟨Or.inl rfl, fun i => Fin.elim0 i⟩ fun i => Fin.elim0 i

example : leaf ∈ A.language := ⟨true, rfl, finish true⟩

example : leaf ∉ ({A with step := fun _ _ _ => False} : TopDownTreeAutomaton L Bool).language := by
  rintro ⟨q, _, h⟩
  cases h with
  | func hstep _ => exact hstep

private theorem acceptsTree : tree ∈ A.language :=
  ⟨true, rfl, .func (qs := fun _ => false) ⟨Or.inr rfl, fun _ => rfl⟩
    (fun _ => finish false)⟩

example : tree ∈ A.toBottomUp.language := A.language_toBottomUp.symm ▸ acceptsTree

example : ¬ A.Rewrites false tree := by
  rintro ⟨h, _⟩
  have : 2 = 0 ∨ false = true := h.1
  simp at this

example : A.Deterministic := by
  refine ⟨⟨true, rfl, fun _ h => h⟩, ?_⟩
  intro n q f v w hv hw
  exact funext fun i => (hv.2 i).trans (hw.2 i).symm

example : ¬ A.toBottomUp.Deterministic := by
  intro h
  have e : false = true :=
    h a Fin.elim0 (q := false) (q' := true) ⟨Or.inl rfl, fun i => Fin.elim0 i⟩
      ⟨Or.inl rfl, fun i => Fin.elim0 i⟩
  exact Bool.noConfusion e

-- Two distinct child tuples are allowed for the same parent and symbol.
private def branching : TopDownTreeAutomaton L Bool where
  initial := {true}
  step _ _ _ := True

example : ¬ branching.Deterministic := by
  intro h
  have e := h.2 true fork (v := fun _ => false) (w := fun _ => true) trivial trivial
  exact Bool.noConfusion (congrFun e 0)

example : leaf ∉ ({A with initial := ∅} : TopDownTreeAutomaton L Bool).language := by
  simp [TopDownTreeAutomaton.language]

example : ¬ ({A with initial := Set.univ} : TopDownTreeAutomaton L Bool).Deterministic := by
  intro h
  exact Bool.noConfusion (h.1.unique (y₁ := true) (y₂ := false) trivial trivial)

end CSLibExtTest.Computability.Automata.Tree.TopDown
