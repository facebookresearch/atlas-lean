/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BSDEBsdeExistsUnique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

/-!
# A Lipschitz BSDE with Brownian terminal value

The generator is the sum of absolute values. The solution reaches the Brownian value at time
one almost surely, and every other solution agrees with it in the process norm.
-/

open MeasureTheory ProbabilityTheory MathlibExt.Probability.BSDE
open scoped NNReal ENNReal

namespace MathlibExtTest.Probability.Process.BSDEBsdeExistsUnique

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 ‹MeasurableSpace Ω›} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun t ↦ B t ω)
    (hF : IsAugmentedBrownianFiltration P F B) :
    ∃ Y Z, IsBSDESolution P F B 1 (fun _ _ y z ↦ |y| + |z|) (B 1) Y Z ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t ↦ Y t ω) (Set.Iic 1)) ∧ Y 1 =ᵐ[P] B 1 ∧
      ∀ Y' Z', IsBSDESolution P F B 1 (fun _ _ y z ↦ |y| + |z|) (B 1) Y' Z' →
        ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) 1, ‖Y u.toNNReal ω - Y' u.toNNReal ω‖ₑ ^ 2 +
          ‖Z u.toNNReal ω - Z' u.toNNReal ω‖ₑ ^ 2) ∂P = 0 := by
  have hm : Measurable[F 1] (B 1) := by
    apply Measurable.of_comap_le
    rw [hF 1]
    exact le_sup_of_le_left (le_iSup₂_of_le 1 le_rfl le_rfl)
  obtain ⟨⟨Y, Z, h, hcont⟩, hu⟩ := MathlibExt.Probability.BSDEWanted.bsde_existsUnique
    hB hc hF (g := fun _ _ y z ↦ |y| + |z|) (fun _ _ ↦ isProgressive_const F _) (by
      intro y z
      simp only [lintegral_const, measure_univ, mul_one]
      exact ENNReal.mul_ne_top (by simp) (by simp [Real.volume_Ioc]))
    (μ := 1) (by
      intro _ _ y y' z z'
      rw [one_mul, add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add (abs_abs_sub_abs_le_abs_sub _ _)
        (abs_abs_sub_abs_le_abs_sub _ _))) hm
    (hB.toIsPreBrownianReal.hasLaw_eval 1).hasGaussianLaw.memLp_two
  refine ⟨Y, Z, h, hcont, ?_, fun Y' Z' ↦ hu Y Z Y' Z' h⟩
  filter_upwards [h.2.2.2.2.2 1 le_rfl] with ω e
  simpa using e

end MathlibExtTest.Probability.Process.BSDEBsdeExistsUnique
