/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.BhattacharyyaParameter

/-!
# Tests for symmetric binary-input channels and the Bhattacharyya parameter
-/

@[expose] public section

open _root_.InformationTheory _root_.InformationTheory.PolarTransform

namespace MathlibExtTest.InformationTheory.BhattacharyyaParameter

/-- The noiseless channel on `Bool`: the output is the input. -/
noncomputable def noiseless : Bool → PMF Bool := PMF.pure

/-- The useless channel on `Bool`: the output is `true` whatever the input. -/
noncomputable def useless : Bool → PMF Bool := fun _ ↦ PMF.pure true

/-- The noiseless channel is symmetric, with the involution `not` of the outputs. -/
theorem noiseless_isSymmetricChannel : IsSymmetricChannel noiseless :=
  ⟨not, Bool.not_not, fun y ↦ by cases y <;> simp [noiseless, PMF.pure_apply]⟩

/-- The noiseless channel has Bhattacharyya parameter `0`. -/
theorem bhattacharyyaParameter_noiseless : bhattacharyyaParameter noiseless = 0 := by
  simp [bhattacharyyaParameter, tsum_fintype, noiseless, PMF.pure_apply]

/-- The useless channel has Bhattacharyya parameter `1`, the upper end of `[0, 1]`. -/
theorem bhattacharyyaParameter_useless : bhattacharyyaParameter useless = 1 := by
  simp [bhattacharyyaParameter, tsum_fintype, useless, PMF.pure_apply]

/-- On the countable output alphabet `ℕ`, `Z(W) ∈ [0, 1]`. -/
example (W : Bool → PMF ℕ) : 0 ≤ bhattacharyyaParameter W ∧ bhattacharyyaParameter W ≤ 1 :=
  bhattacharyyaParameter_mem_Icc W

/-- The identity decision rule is maximum-likelihood for the noiseless channel, so its error
probability for a uniform bit is at most `Z = 0`. -/
example : ∑ x, (1 / 2) * ∑' y, (if id y ≠ x then (noiseless x y).toReal else 0) ≤ 0 := by
  refine (mlError_le_bhattacharyyaParameter noiseless id fun x y ↦ ?_).2.trans_eq
    bhattacharyyaParameter_noiseless
  cases x <;> cases y <;> simp [noiseless, PMF.pure_apply]

/-- A maximum-likelihood rule for the useless channel may break the tie either way; the bound
`Z = 1` holds for each input. -/
example (x : Bool) :
    ∑' y, (if (fun _ : Bool ↦ false) y ≠ x then (useless x y).toReal else 0) ≤ 1 := by
  exact ((mlError_le_bhattacharyyaParameter useless (fun _ ↦ false) (fun _ _ ↦ le_rfl)).1
    x).trans_eq bhattacharyyaParameter_useless

/-- On a finite alphabet the sum `I(W)` is main's `symmetricCapacity`. -/
example (W : Bool → PMF (Fin 3)) : symmetricCapacity W = symmetricCapacitySum W :=
  symmetricCapacity_eq_symmetricCapacitySum W

/-- For the noiseless channel the uniform input attains the largest mutual information. -/
example (P : MeasureTheory.ProbabilityMeasure Bool) :
    KernelChannel.mutualInfoNats (channelKernel noiseless) P ≤
      ENNReal.ofReal (symmetricCapacitySum noiseless * Real.log 2) :=
  noiseless_isSymmetricChannel.isGreatest_mutualInfoNats.2 ⟨P, rfl⟩

/-- On the countable output alphabet `ℕ`, `I(W) ln 2` is the mutual information under a uniform
input. -/
example (W : Bool → PMF ℕ) :
    KernelChannel.mutualInfoNats (channelKernel W)
        ⟨(PMF.uniformFintype Bool).toMeasure, inferInstance⟩ =
      ENNReal.ofReal (symmetricCapacitySum W * Real.log 2) :=
  mutualInfoNats_channelKernel_uniform W

end MathlibExtTest.InformationTheory.BhattacharyyaParameter

end
