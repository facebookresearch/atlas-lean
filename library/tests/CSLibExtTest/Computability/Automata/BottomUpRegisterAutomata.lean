/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Automata.BottomUpRegisterAutomata

/-!
# Tests for bottom-up register automata over an algebra

Checks of `CSLibExt.Computability.Automata.BottomUpRegisterAutomata` with an ordinary import, over
the composition algebra of univariate rational polynomials:

* the automaton with one nullary symbol, one state, one transition and no registers, whose
  state outputs the constant polynomial `5`, is deterministic, outputs `5` on the leaf and, by the
  theorem, nothing else;
* the automaton with two states, each reached by its own transition on the nullary symbol and
  outputting `0` and `1` respectively, outputs both values on the leaf, so it is not functional:
  determinism cannot be dropped.
-/

open Cslib.BottomUpRegisterAutomataWanted

namespace BottomUpRegisterAutomataTest

/-- The constant function with value `c`, as a polynomial function of no registers. -/
private noncomputable def constOut (c : Polynomial ℚ) :
    {f : (Fin 0 → Polynomial ℚ) → Polynomial ℚ // compositionAlgebra.IsPolynomial f} :=
  ⟨fun _ => c, ⟨FirstOrder.Language.Term.var (Sum.inl c), fun _ => rfl⟩⟩

/-- The transition on a nullary symbol into the state `q`, with no registers. -/
private noncomputable def leafTransition {State : Type} (q : State) :
    RegisterTransition compositionAlgebra State 0 0 where
  children := Fin.elim0
  parent := q
  update := fun _ => Fin.elim0
  polynomial := fun j => j.elim0

/-- One nullary symbol, one state and one transition; the state outputs the constant `5`. -/
private noncomputable def five : BottomUpRegisterAutomaton compositionAlgebra Unit Unit where
  finite_states := inferInstance
  finite_alphabet := inferInstance
  rank := fun _ => 0
  registers := 0
  transitions := fun _ => {leafTransition ()}
  finite_transitions := by
    refine (Set.finite_singleton (⟨(), leafTransition ()⟩ :
      Σ _ : Unit, RegisterTransition compositionAlgebra Unit 0 0)).subset ?_
    rintro ⟨⟨⟩, d⟩ hd
    obtain rfl : d = leafTransition () := hd
    exact Set.mem_singleton _
  out := fun _ => some (constOut 5)

/-- The leaf: the nullary symbol with no children. -/
private def leaf : five.Tree := WType.mk () Fin.elim0

private theorem five_deterministic : five.Deterministic := fun _ _ _ hd he _ =>
  (Set.mem_singleton_iff.mp hd).trans (Set.mem_singleton_iff.mp he).symm

private theorem five_semantics_leaf : five.Semantics leaf 5 := by
  refine ⟨(), Fin.elim0, constOut 5, ?_, rfl, rfl⟩
  exact BottomUpRegisterAutomaton.Reaches.step (M := five) () (leafTransition ())
    (Set.mem_singleton _) Fin.elim0 Fin.elim0 (fun i => i.elim0)

example : five.Functional :=
  bottom_up_register_automata_deterministic_functional compositionAlgebra five five_deterministic

example (y : Polynomial ℚ) (hy : five.Semantics leaf y) : y = 5 :=
  bottom_up_register_automata_deterministic_functional compositionAlgebra five five_deterministic
    leaf y 5 hy five_semantics_leaf

/-- One nullary symbol, two states, each reached by its own transition; the state `b` outputs
the constant `1` if `b` is `true` and `0` otherwise. -/
private noncomputable def twoOutputs : BottomUpRegisterAutomaton compositionAlgebra Bool Unit where
  finite_states := inferInstance
  finite_alphabet := inferInstance
  rank := fun _ => 0
  registers := 0
  transitions := fun _ => {leafTransition true, leafTransition false}
  finite_transitions := by
    refine (Set.toFinite ({⟨(), leafTransition true⟩, ⟨(), leafTransition false⟩} :
      Set (Σ _ : Unit, RegisterTransition compositionAlgebra Bool 0 0))).subset ?_
    rintro ⟨⟨⟩, d⟩ hd
    rcases hd with hd | hd
    · obtain rfl : d = leafTransition true := hd
      exact Or.inl rfl
    · obtain rfl : d = leafTransition false := hd
      exact Or.inr rfl
  out := fun b => some (constOut (if b then 1 else 0))

private theorem twoOutputs_semantics (b : Bool) :
    twoOutputs.Semantics (WType.mk () Fin.elim0) (if b then 1 else 0) := by
  refine ⟨b, Fin.elim0, constOut (if b then 1 else 0), ?_, rfl, rfl⟩
  have hb : leafTransition b ∈ twoOutputs.transitions () := by
    cases b
    · exact Or.inr rfl
    · exact Or.inl rfl
  exact BottomUpRegisterAutomaton.Reaches.step (M := twoOutputs) () (leafTransition b) hb
    Fin.elim0 Fin.elim0 (fun i => i.elim0)

example : ¬ twoOutputs.Functional := fun h =>
  absurd (h _ _ _ (twoOutputs_semantics true) (twoOutputs_semantics false)) (by simp)

end BottomUpRegisterAutomataTest
