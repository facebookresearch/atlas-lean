/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.Modal.StepwiseRemovalUniversal

open Cslib.Modal.StepwiseRemoval

-- Expand both the conjunction and the dual of removal into primitive syntax.
example {I A : Type*} (φ : Formula I A) :
    φ.universal = .neg (.or (.neg φ) (.neg (.neg (.remove (.neg φ) (.neg .bot))))) := rfl

-- Even with no relation indices or other worlds, the current world still matters.
private def singletonModel : Model Unit Empty Bool :=
  ⟨⟨fun i ↦ i.elim⟩, fun _ a ↦ a = true⟩

example : ¬ Satisfies singletonModel () (.universal (.atom false)) :=
  fun h ↦ h (.inl Bool.noConfusion)

example : Satisfies singletonModel () (.universal (.atom true)) := by
  rintro (h | h)
  · exact h rfl
  · apply h
    rintro ⟨t, hne, -⟩
    exact hne (Subsingleton.elim _ _)

-- An inaccessible world where the atom fails also falsifies the universal formula.
private def discreteModel : Model Bool Empty Unit :=
  ⟨⟨fun i ↦ i.elim⟩, fun s _ ↦ s = true⟩

example : ¬ Satisfies discreteModel true (.universal (.atom ())) :=
  fun h ↦ h (.inr fun k ↦
    k ⟨⟨false, Set.mem_univ _⟩, Bool.noConfusion, Bool.noConfusion, not_false⟩)
