/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StepwiseRemovalSemantics

namespace StepwiseRemovalSemanticsTest

open Cslib.Logic.StepwiseRemovalWanted Cslib.Modal.StepwiseRemoval

private def semantics : MlsrSemantics.{0, 0, 0} Bool := mlsrSemantics Bool

-- The true index reaches the world labelled `true` from `false`.
private def chain : RelModel Bool Bool Bool :=
  ⟨⟨false⟩, fun i s t ↦ i = true ∧ s = false ∧ t = true, fun s a ↦ s = a⟩

example : semantics.satisfies chain false (.dia true (.atom true)) :=
  (semantics.satisfies_dia _ _ _ _).mpr
    ⟨true, ⟨rfl, rfl, rfl⟩, (semantics.satisfies_atom _ _ _).mpr rfl⟩

example :
    semantics.satisfies chain false (.remove (.atom true) (.neg (.dia true (.atom true)))) := by
  apply (semantics.satisfies_remove _ _ _ _).mpr
  refine ⟨true, Bool.noConfusion, (semantics.satisfies_atom _ _ _).mpr rfl, ?_⟩
  apply (semantics.satisfies_neg _ _ _).mpr
  intro h
  obtain ⟨t, hrel, _⟩ := (semantics.satisfies_dia _ _ _ _).mp h
  exact t.property hrel.2.2

example : ¬ semantics.satisfies chain false (.remove (.atom false) Formula.top) := by
  intro h
  obtain ⟨t, hne, hguard, _⟩ := (semantics.satisfies_remove _ _ _ _).mp h
  exact hne ((semantics.satisfies_atom chain t false).mp hguard)

end StepwiseRemovalSemanticsTest
