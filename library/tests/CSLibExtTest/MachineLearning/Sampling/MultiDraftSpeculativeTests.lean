/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sampling.MultiDraftSpeculative

/-!
# Tests for speculative sampling with several drafts

* For the uniform law on two tokens and two drafts from the point mass at the first token, some
  draft is accepted with probability $1/2$: the second draft adds nothing.
* With the second draft from the point mass at the other token, some draft is accepted surely.
-/

namespace CSLibExtTest.MachineLearning.Sampling.MultiDraftSpeculative

open scoped ENNReal
open Cslib.MachineLearning.Sampling.MultiDraftSpeculative

-- The uniform law on two tokens.
private noncomputable def half : PMF Bool :=
  PMF.ofFintype (fun _ => 2⁻¹) (by rw [Fintype.sum_bool, ENNReal.inv_two_add_inv_two])

-- `2⁻¹ - 1 = 0` in the extended nonnegative reals.
private theorem inv_two_sub_one : (2⁻¹ : ℝ≥0∞) - 1 = 0 :=
  tsub_eq_zero_of_le (ENNReal.inv_le_one.2 one_le_two)

-- After a rejected draft `true`, the residual of the uniform law is the point mass at `false`.
private theorem residual_uniform :
    Cslib.MachineLearning.Sampling.SpeculativeSampling.residual half (PMF.pure true) =
      PMF.pure false := by
  have hsum : ∑' y, (half y - PMF.pure true y) = 2⁻¹ := by
    rw [tsum_bool]
    simp [half, PMF.ofFintype_apply, PMF.pure_apply, inv_two_sub_one]
  ext y
  rw [Cslib.MachineLearning.Sampling.SpeculativeSampling.residual]
  split_ifs with h
  · rw [hsum] at h; simp at h
  · rw [PMF.normalize_apply, hsum, inv_inv]
    cases y <;> simp [half, PMF.ofFintype_apply, PMF.pure_apply, inv_two_sub_one,
      ENNReal.inv_mul_cancel]

-- The overlap of the uniform law with the point mass at `true` is `1/2`.
private theorem overlap_uniform :
    ∑' x, min (half x) (PMF.pure true x) = 2⁻¹ := by
  rw [tsum_bool]
  simp [half, PMF.ofFintype_apply, PMF.pure_apply]

/-- For the uniform law on two tokens and two drafts from the point mass at `true`, some draft is
accepted with probability $1/2$. -/
example : (multiStep half [PMF.pure true, PMF.pure true]).map Prod.snd
    true = 2⁻¹ := by
  rw [multiStep_accept]
  simp only [rejectAll, overlap_uniform, residual_uniform, mul_one]
  rw [tsum_bool]
  simp [PMF.pure_apply, ENNReal.one_sub_inv_two]

/-- With the second draft from the point mass at `false`, some draft is accepted surely. -/
example : (multiStep half [PMF.pure true, PMF.pure false]).map Prod.snd
    true = 1 := by
  rw [multiStep_accept]
  simp only [rejectAll, overlap_uniform, residual_uniform, mul_one]
  rw [tsum_bool]
  simp [PMF.pure_apply]

end CSLibExtTest.MachineLearning.Sampling.MultiDraftSpeculative
