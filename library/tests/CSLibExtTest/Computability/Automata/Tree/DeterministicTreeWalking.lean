/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Tree.DeterministicTreeWalking

/-! Examples and checks for `CSLibExt.Computability.Automata.Tree.DeterministicTreeWalking`. -/

namespace CSLibExtTest.Computability.Automata.Tree.DeterministicTreeWalking

open FirstOrder
open Cslib.Automata
open Cslib.Automata.DeterministicTreeWalkingAutomaton
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- The function symbols of `unaryLanguage`: one symbol `z` of rank `0` and one symbol `s` of
rank `1`. -/
private abbrev unaryFunctions : ℕ → Type
  | 0 => Unit
  | 1 => Unit
  | _ + 2 => Empty

/-- The ranked alphabet with one symbol of rank `0` and one of rank `1`, as a first-order language
without relation symbols. -/
private abbrev unaryLanguage : Language := ⟨unaryFunctions, fun _ => Empty⟩

/-- Each arity of `unaryLanguage` has finitely many symbols. -/
private instance (n : ℕ) : Finite (unaryLanguage.Functions n) := by
  match n with
  | 0 => exact (inferInstance : Finite Unit)
  | 1 => exact (inferInstance : Finite Unit)
  | _ + 2 => exact (inferInstance : Finite Empty)

/-- The ranked alphabet of `unaryLanguage` is finite. -/
private instance : Finite (Symbol unaryLanguage) :=
  finite_ranked_symbols_of_arity_lt unaryLanguage 2 fun n f => by
    match n, f with
    | 0, _ => decide
    | 1, _ => decide
    | _ + 2, f => exact (f : Empty).elim

/-- The leaf `z`. -/
private def zLeaf : unaryLanguage.Term Empty := .func (l := 0) () Fin.elim0

/-- The tree `s(t)`. -/
private def sNode (t : unaryLanguage.Term Empty) : unaryLanguage.Term Empty :=
  .func (l := 1) () fun _ => t

/-- The transition maps of `descend`: at `s` move to the only child, at `z` accept, in every state
and at every position. -/
private noncomputable def descendTransition : ∀ {n : ℕ}, unaryLanguage.Functions n → Unit →
    Option (Fin (maxArity unaryLanguage)) → TreeWalkingAction Unit n
  | 0, _, _, _ => .accept
  | 1, _, _, _ => .down () 0
  | _ + 2, f, _, _ => (f : Empty).elim

/-- A one-state automaton that walks down to the leaf and accepts there. -/
private noncomputable def descend : DeterministicTreeWalkingAutomaton unaryLanguage Unit where
  init := ()
  transition := descendTransition

/-- `descend` accepts `s(s(z))`: from the root it moves to the child `0` twice and accepts at the
leaf. -/
example : sNode (sNode zLeaf) ∈ descend.language := by
  rw [mem_language_iff]
  refine ⟨((), [0, 0]), ?_, ?_⟩
  · refine .tail (b := ((), [0])) (.single ?_) ?_
    · rw [next_iff]
      refine ⟨1, (), fun _ => sNode zLeaf, by rw [subtreeAt_nil]; rfl, Or.inr ⟨0, rfl, rfl⟩⟩
    · rw [next_iff]
      refine ⟨1, (), fun _ => zLeaf, ?_, Or.inr ⟨0, rfl, rfl⟩⟩
      rw [sNode, subtreeAt_func_cons]
      simp [subtreeAt_nil, sNode]
  · rw [acceptsAt_iff]
    refine ⟨0, (), Fin.elim0, ?_, rfl⟩
    rw [sNode, subtreeAt_func_cons]
    simp only [dite_true, Nat.zero_lt_one]
    rw [sNode, subtreeAt_func_cons]
    simp [subtreeAt_nil, zLeaf]

/-- The transition maps of `walkOut`: at every symbol, in every state and at every position, move
to the parent. -/
private noncomputable def walkOutTransition : ∀ {n : ℕ}, unaryLanguage.Functions n → Unit →
    Option (Fin (maxArity unaryLanguage)) → TreeWalkingAction Unit n
  | _, _, _, _ => .up ()

/-- A one-state automaton that moves to the parent at once. -/
private noncomputable def walkOut : DeterministicTreeWalkingAutomaton unaryLanguage Unit where
  init := ()
  transition := walkOutTransition

/-- `walkOut` does not accept the leaf `z`: its only step would move to the parent of the root,
which ends the run without acceptance. -/
example : zLeaf ∉ walkOut.language := by
  rw [mem_language_iff]
  rintro ⟨c, hrun, hacc⟩
  have hstart : ∀ c', ¬ walkOut.Next zLeaf ((), []) c' := by
    intro c' hnext
    rw [next_iff] at hnext
    obtain ⟨_, _, _, _, ⟨_, hne, _⟩ | ⟨_, hdown, _⟩⟩ := hnext
    · exact hne rfl
    · cases hdown
  have hc : c = ((), []) := by
    clear hacc
    induction hrun with
    | refl => rfl
    | tail _ hnext ih => subst ih; exact absurd hnext (hstart _)
  subst hc
  rw [acceptsAt_iff] at hacc
  obtain ⟨_, _, _, _, hacc⟩ := hacc
  cases hacc

end CSLibExtTest.Computability.Automata.Tree.DeterministicTreeWalking
