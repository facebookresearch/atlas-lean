/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Tree.ParikhTreeAutomaton

/-! Examples and checks for `CSLibExt.Computability.Automata.Tree.ParikhTreeAutomaton`. -/

namespace CSLibExtTest.Computability.Automata.Tree.ParikhTreeAutomaton

open FirstOrder
open Cslib.Automata
open Cslib.Unification.FirstOrderTerms (Symbol)

/-- The function symbols of `binaryLanguage`: one symbol `c` of rank `0` and one symbol `f` of
rank `2`. -/
private def binaryFunctions : ℕ → Type
  | 0 => Unit
  | 2 => Unit
  | _ => Empty

/-- The ranked alphabet with one symbol of rank `0` and one of rank `2`, as a first-order language
without relation symbols. -/
private def binaryLanguage : Language := ⟨binaryFunctions, fun _ => Empty⟩

/-- Each arity of `binaryLanguage` has finitely many symbols. -/
private instance (n : ℕ) : Finite (binaryLanguage.Functions n) := by
  match n with
  | 0 => exact (inferInstance : Finite Unit)
  | 1 => exact (inferInstance : Finite Empty)
  | 2 => exact (inferInstance : Finite Unit)
  | _ + 3 => exact (inferInstance : Finite Empty)

/-- The ranked alphabet of `binaryLanguage` is finite. -/
private instance : Finite (Symbol binaryLanguage) :=
  finite_ranked_symbols_of_arity_lt binaryLanguage 3 fun n f => by
    match n, f with
    | 0, _ => decide
    | 1, f => exact (f : Empty).elim
    | 2, _ => decide
    | _ + 3, f => exact (f : Empty).elim

/-- The leaf `c`. -/
private def cLeaf : binaryLanguage.Term Empty := .func (l := 0) () Fin.elim0

/-- The tree `f(t, t)`, with two copies of `t` as children. -/
private def fTwice (t : binaryLanguage.Term Empty) : binaryLanguage.Term Empty :=
  .func (l := 2) () fun _ => t

/-- The transition `q → c` to the leaf `c`. -/
private def leafStep : ParikhTreeTransition binaryLanguage Unit 1 :=
  ⟨(), 0, (), Fin.elim0, Fin.elim0⟩

/-- The transition `q → f(q((1)), q((1)))`, which adds `1` to the counter of both children. -/
private def nodeStep : ParikhTreeTransition binaryLanguage Unit 1 :=
  ⟨(), 2, (), fun _ => (), fun _ _ => 1⟩

/-- A one-state, one-counter automaton with the transitions `leafStep` and `nodeStep` whose set `C`
is `{(1)}`: it accepts a path when the path holds exactly one symbol `f`. -/
private def oneStep : ParikhTreeAutomaton binaryLanguage Unit 1 where
  init := ()
  transitions := {leafStep, nodeStep}
  finite_transitions := Set.toFinite _
  accepting := {fun _ => 1}
  isSemilinear_accepting := Cslib.Language.isSemilinear_singleton _

/-- The tree `f(c, c)` lies in the language of `oneStep`: the vector of each of its two paths is
`(1)`. -/
example : fTwice cLeaf ∈ oneStep.language := by
  rw [ParikhTreeAutomaton.mem_language_iff]
  refine .step (τ := nodeStep) (Or.inr rfl) (fun h => absurd h (by decide)) fun _ => ?_
  refine .step (τ := leafStep) (Or.inl rfl) (fun _ => ?_) fun i => i.elim0
  funext _
  rfl

/-- The leaf `c` alone does not lie in the language of `oneStep`: the vector of its path is `(0)`,
which is not in `C`. -/
example : cLeaf ∉ oneStep.language := by
  rw [ParikhTreeAutomaton.mem_language_iff, ParikhTreeAutomaton.produces_iff]
  rintro ⟨τ, hτ, ts, -, heq, hleaf, -⟩
  rcases hτ with rfl | rfl
  · have h := congrFun (hleaf rfl) 0
    exact absurd h (by decide)
  · cases heq

end CSLibExtTest.Computability.Automata.Tree.ParikhTreeAutomaton
