/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-! # Affine contrasts of a finite product of standard normal laws -/

public section

open MeasureTheory Finset

namespace ProbabilityTheory

/-- An affine contrast of independent standard normals has mean `d` and variance
`∑ i, a i ^ 2`, including all weights zero. Combine this law with
`MeasureTheory.TendstoInDistribution.continuous_comp` to take a contrast of a joint weak limit. -/
theorem hasLaw_affine_normal {ℓ : ℕ} (a : Fin ℓ → ℝ) (d : ℝ) :
    HasLaw (fun z : Fin ℓ → ℝ => d + ∑ i, a i * z i)
      (gaussianReal d (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _)))
      (Measure.pi fun _ => gaussianReal 0 1) := by
  let P := Measure.pi fun _ : Fin ℓ => gaussianReal 0 1
  let X := fun (i : Fin ℓ) (z : Fin ℓ → ℝ) => a i * z i
  have hX (i) : HasLaw (X i) (gaussianReal 0 (NNReal.mk (a i ^ 2) (sq_nonneg _))) P := by
    simpa [P, X] using gaussianReal_const_mul
      (measurePreserving_eval (fun _ : Fin ℓ => gaussianReal 0 1) i).hasLaw (a i)
  have hind : iIndepFun X P := iIndepFun_pi (X := fun i x => a i * x) (fun i => by fun_prop)
  have hg := hind.hasGaussianLaw_fun_sum fun i => (hX i).hasGaussianLaw
  have hm : (∫ z, ∑ i, X i z ∂P) = 0 := by
    rw [integral_finsetSum _ fun i _ => (hX i).hasGaussianLaw.integrable]
    simp only [fun i => (hX i).integral_eq, integral_id_gaussianReal, Finset.sum_const_zero]
  have hv : variance (fun z => ∑ i, X i z) P = ∑ i, a i ^ 2 := by
    rw [show (fun z => ∑ i, X i z) = ∑ i, X i from by ext; simp]
    rw [IndepFun.variance_sum (fun i _ => (hX i).hasGaussianLaw.memLp_two)
      (fun _ _ _ _ hij => hind.indepFun hij)]
    refine sum_congr rfl fun i _ => ?_
    rw [← variance_id_map (hX i).aemeasurable, (hX i).map_eq, variance_id_gaussianReal,
      NNReal.coe_mk]
  have hsum : HasLaw (fun z => ∑ i, X i z)
      (gaussianReal 0 (∑ i, NNReal.mk (a i ^ 2) (sq_nonneg _))) P := by
    refine ⟨hg.aemeasurable, ?_⟩
    rw [hg.map_eq_gaussianReal, hm, hv]
    congr 1
    apply NNReal.eq
    rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg (a i)), NNReal.coe_sum]
    rfl
  simpa [X] using gaussianReal_const_add hsum d

end ProbabilityTheory
