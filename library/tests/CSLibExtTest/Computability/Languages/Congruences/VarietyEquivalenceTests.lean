/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Languages.Congruences.VarietyEquivalence
import Batteries.Tactic.Lint

/-!
# Tests for the finite-monoid variety equivalence

The forward map applied to the pseudovariety of all finite monoids gives precisely regular
languages. Its inverse recovers the aperiodic pseudovariety from that variety's languages.
-/

open Cslib.Language
open scoped Computability

private theorem allMonoids : IsPseudovariety (fun _ [_] [_] ↦ True) := by
  simp [IsPseudovariety]

example {α : Type} [Finite α] (L : Language α) :
    (monoidVarietyEquiv ⟨_, allMonoids⟩).1 L ↔ L.IsRegular := by
  constructor
  · rintro ⟨hfin, _⟩
    let _ := hfin
    exact isRegular_of_finite_syntacticMonoid L
  · intro hL
    exact ⟨finite_syntacticMonoid_of_isRegular hL, trivial⟩

example (M : Type) [Monoid M] [Finite M] :
    generatedSyntacticMonoids
      (monoidVarietyEquiv ⟨_, aperiodic_isPseudovariety⟩).1 M ↔ IsAperiodic M := by
  change (monoidVarietyEquiv.symm (monoidVarietyEquiv ⟨_, aperiodic_isPseudovariety⟩)).1 M ↔ _
  rw [Equiv.symm_apply_apply]

#print axioms monoidVarietyEquiv
#lint only unusedArguments in CSLibExt.Computability.Languages.Congruences.VarietyEquivalence
