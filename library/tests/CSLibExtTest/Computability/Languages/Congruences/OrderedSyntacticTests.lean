/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.OrderedSyntactic
import Batteries.Tactic.Lint

/-!
# Tests for the syntactic order and the syntactic semigroup

The empty alphabet has no nonempty word. In the language of words containing `true`, the
class of `[true]` lies strictly below the empty-word class in Pin's order.
-/

open Cslib.Language
open scoped Computability

example (L : Set (FreeSemigroup Empty)) : IsEmpty (syntacticSemigroup L) :=
  ⟨fun q ↦ by
    obtain ⟨w, _⟩ := syntacticSemigroupMorphism_surjective L q
    exact w.head.elim⟩

private def containsTrue : Language Bool := {w | true ∈ w}

example : let f := syntacticMorphism containsTrue
    (syntacticOrder containsTrue).le (f (FreeMonoid.of true)) 1 ∧
      ¬ (syntacticOrder containsTrue).le 1 (f (FreeMonoid.of true)) := by
  dsimp only
  constructor
  · intro u v _
    obtain ⟨x, rfl⟩ := syntacticMorphism_surjective _ u
    obtain ⟨y, rfl⟩ := syntacticMorphism_surjective _ v
    rw [← map_mul, ← map_mul, ← recognizes_syntacticMorphism]
    change true ∈ (x * FreeMonoid.of true * y).toList
    simp
  · intro h
    have ha : syntacticMorphism containsTrue (FreeMonoid.of true) ∈ syntacticAccept containsTrue :=
      (recognizes_syntacticMorphism _ _).mp (by change true ∈ [true]; simp)
    have he := syntacticOrder_accept_lower containsTrue h ha
    rw [← map_one (syntacticMorphism containsTrue), ← recognizes_syntacticMorphism] at he
    exact List.not_mem_nil he

#print axioms syntacticOrder_mul
#print axioms syntacticSemigroupMorphism_eq_iff
#lint only unusedArguments in CSLibExt.Computability.Languages.Congruences.OrderedSyntactic
