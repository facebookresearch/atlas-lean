/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Mechanics.WahbaLoss
import Mathlib.Tactic.NormNum

/-!
# Tests for Wahba's loss on one pair of perpendicular directions

## i. Overview

The measured body direction is the second coordinate vector and the reference direction is the
first. Their weight is two. Interchanging the roles of the directions transposes the profile.

## ii. Key results

The zero matrix has loss one, the identity has loss two, and an observation of weight zero
contributes no loss even though the directions do not match.

## iii. Table of contents

* Values of the loss before and after rescaling.
* The two off-diagonal entries of the profile and an exact fit.
* An improper orthogonal matrix in the trace formula.

## iv. References

* F. L. Markley, *Statistical Attitude Determination*, Eqs. (1)–(5).
-/

open Matrix WantedExt.Physics

private noncomputable abbrev observation : WahbaData where
  n := 1
  hn := le_rfl
  b := fun _ => EuclideanSpace.single 1 1
  r := fun _ => EuclideanSpace.single 0 1
  hb := fun _ => by simp [EuclideanSpace.single]
  hr := fun _ => by simp [EuclideanSpace.single]
  a := fun _ => 2
  ha := fun _ => by norm_num

-- The loss is defined even at a non-orthogonal matrix.
example : (wahba_loss_function observation).val 0 = 1 := by
  norm_num [wahba_loss_function, WahbaData.loss, observation, EuclideanSpace.single]

private lemma identity_loss : observation.loss 1 = 2 := by
  unfold WahbaData.loss
  simp only [Matrix.one_mulVec, WithLp.toLp_ofLp]
  unfold observation
  norm_num [norm_sub_sq_real, EuclideanSpace.inner_single_left, EuclideanSpace.single,
    PiLp.single_apply]

example : (observation.scaleWeights 3 (by norm_num)).loss 1 = 6 := by
  rw [WahbaData.loss_scaleWeights, identity_loss]
  norm_num

example : (observation.scaleWeights 0 le_rfl).loss 1 = 0 ∧ observation.b 0 ≠ observation.r 0 := by
  constructor
  · rw [WahbaData.loss_scaleWeights, zero_mul]
  · intro h
    have h₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
    unfold observation at h₁
    norm_num [EuclideanSpace.single, PiLp.single_apply] at h₁

-- The body direction indexes rows and the reference direction indexes columns, not vice versa.
example : observation.attitudeProfile 1 0 = 2 ∧ observation.attitudeProfile 0 1 = 0 := by
  unfold WahbaData.attitudeProfile observation
  norm_num [Matrix.vecMulVec_apply, EuclideanSpace.single, PiLp.single_apply]

-- The trace formula also applies to the improper orthogonal matrix -I.
example : observation.loss (-1) = 2 := by
  have h : (-1 : Matrix (Fin 3) (Fin 3) ℝ) ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff']
    simp
  rw [observation.loss_eq_sum_sub_trace _ h]
  unfold WahbaData.attitudeProfile observation
  norm_num [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, EuclideanSpace.single,
    PiLp.single_apply, Fin.sum_univ_three]

-- The single-entry matrix sends the first coordinate vector exactly to the second.
example : observation.loss (Matrix.single 1 0 1) = 0 := by
  apply (WahbaData.loss_eq_zero_iff ..).2
  intro i _
  ext j
  simp [Matrix.mulVec, dotProduct, Matrix.single, EuclideanSpace.single, PiLp.single_apply,
    eq_comm]
