/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.SchwarzRigidity
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Tests for the derivative bound and rigidity in the Schwarz lemma

* The identity map attains the derivative bound at `0`. The scalar given by rigidity is `1`.
* The rotation `z ↦ i z` keeps the modulus of the nonzero point `1/2`, so the theorem applies
  through its second hypothesis.
-/

namespace MathlibExtTest.Analysis.Complex.SchwarzRigidity

open Set MathlibExt.Analysis.Complex.SchwarzRigidity
open MathlibExt.Analysis.Complex.InjectiveDiskMapExtremalDerivWanted (unitDisk)

/-- The identity attains the derivative bound at the origin. -/
example : ∃ L : ℂ →L[ℂ] ℂ, HasFDerivAt id L 0 ∧ ‖L 1‖ = 1 := by
  obtain ⟨L, hL, hle⟩ := schwarz_derivative_bound (f := id) differentiableOn_id (mapsTo_id _) rfl
  refine ⟨L, hL, hle.antisymm ?_⟩
  rw [hL.unique (hasFDerivAt_id 0)]
  simp

/-- For the identity map, the derivative hypothesis holds and the scalar is `1`. -/
example : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ unitDisk, id z = c * z ∧ c = 1 := by
  obtain ⟨c, hc, hfc⟩ := schwarz_rigidity (f := id) differentiableOn_id (mapsTo_id _) rfl
    (Or.inl ⟨ContinuousLinearMap.id ℂ ℂ, hasFDerivAt_id 0, by simp⟩)
  have hhalf : (1 / 2 : ℂ) ∈ unitDisk := by
    simp only [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_ofNat]
    norm_num
  have h1 : c = 1 := by
    have := hfc _ hhalf
    simp only [id_eq] at this
    have h2 : (1 / 2 : ℂ) * (c - 1) = 0 := by linear_combination -this
    rcases mul_eq_zero.1 h2 with h3 | h3
    · norm_num at h3
    · exact sub_eq_zero.1 h3
  exact ⟨c, hc, fun z hz => ⟨hfc z hz, h1⟩⟩

/-- The rotation `z ↦ i z` satisfies the second hypothesis at the point `1/2`. -/
example : ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ z ∈ unitDisk, Complex.I * z = c * z := by
  refine schwarz_rigidity (f := fun z => Complex.I * z)
    (differentiable_id.const_mul Complex.I).differentiableOn (fun z hz => ?_) (mul_zero _)
    (Or.inr ⟨1 / 2, ?_, by norm_num, by simp⟩)
  · simpa [Metric.mem_ball, dist_zero_right, norm_mul] using hz
  · simp only [Metric.mem_ball, dist_zero_right, norm_div, norm_one, Complex.norm_ofNat]
    norm_num

end MathlibExtTest.Analysis.Complex.SchwarzRigidity
