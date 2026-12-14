/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.ConstructiveCausalAbstraction

namespace Cslib.MachineLearning.GraphicalModels.SCM

private noncomputable def oneNodeUnitModel : SCM Unit Unit 1 where
  pa _ := ∅
  noise _ := Convexity.StdSimplex.single ()
  mech _ _ _ := ()

private def oneNodeUnitExactConstructiveAbstraction :
    ExactConstructiveAbstraction oneNodeUnitModel oneNodeUnitModel where
  block _ := {0}
  irrelevant := ∅
  block_nonempty _ := ⟨0, by simp⟩
  blocks_disjoint {y z} hyz := by
    exact (hyz (Subsingleton.elim y z)).elim
  irrelevant_disjoint _ := by simp
  cover := by ext i; simp
  valueMap _ _ := ()
  valueMap_surjective _ a := ⟨fun _ => (), Subsingleton.elim _ a⟩
  exogenousMap := id
  exogenousMap_surjective := Function.surjective_id
  assignmentMap_surjective := by
    intro x
    refine ⟨fun _ => (), ?_⟩
    funext y
    exact Subsingleton.elim _ (x y)
  commutes := by
    intro u WL wL WH wH h
    funext y
    exact Subsingleton.elim _ _

example : Nonempty (ExactConstructiveAbstraction oneNodeUnitModel oneNodeUnitModel) :=
  ⟨oneNodeUnitExactConstructiveAbstraction⟩

end Cslib.MachineLearning.GraphicalModels.SCM
