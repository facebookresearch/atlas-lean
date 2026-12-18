/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.BootstrapBootstrapMeanTendstoMultivariateGaussian
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Gaussian bootstrap mean tests

The cosine of the first coordinate tests two-dimensional Gaussian observations with full-rank
and singular covariance matrices, sampled independently on the infinite product space.

P. J. Bickel and D. A. Freedman, "Some asymptotic theory for the bootstrap",
*Ann. Statist.* 9 (1981) 1196–1217, Theorem 2.2(a).
-/

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped BoundedContinuousFunction
open MathlibExt.Probability.Statistics.BootstrapWanted

namespace MathlibExtTest.Probability.Statistics.BootstrapBootstrapMeanTendstoMultivariateGaussian

private abbrev E := EuclideanSpace ℝ (Fin 2)

private noncomputable abbrev sampleMeasure (S : Matrix (Fin 2) (Fin 2) ℝ) : Measure (ℕ → E) :=
  Measure.infinitePi (fun _ => multivariateGaussian 0 S)

private noncomputable def cosine : E →ᵇ ℝ :=
  { toFun := fun x => Real.cos (x 0)
    continuous_toFun := by fun_prop
    map_bounded' := ⟨2, fun x y => by
      calc dist (Real.cos (x 0)) (Real.cos (y 0))
          ≤ |Real.cos (x 0)| + |Real.cos (y 0)| := by
            simpa only [Real.norm_eq_abs] using
              dist_le_norm_add_norm (Real.cos (x 0)) (Real.cos (y 0))
        _ ≤ 2 := by linarith [Real.abs_cos_le_one (x 0), Real.abs_cos_le_one (y 0)]⟩ }

private theorem gaussian_cosine_limit (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : S.PosSemidef) :
    ∀ᵐ ω ∂sampleMeasure S, Tendsto (fun nm : ℕ × ℕ =>
        (((nm.1 + 1 : ℕ) : ℝ) ^ nm.2)⁻¹ * ∑ I : Fin nm.2 → Fin (nm.1 + 1),
          cosine (Real.sqrt nm.2 • ((nm.2 : ℝ)⁻¹ • ∑ j, ω (I j) -
            ((nm.1 + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (nm.1 + 1), ω i)))
      (atTop ×ˢ atTop) (𝓝 (∫ x, cosine x ∂multivariateGaussian 0 S)) := by
  have hmeas (i : ℕ) : Measurable (fun ω : ℕ → E => ω i) := measurable_pi_apply i
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → E) => ω i) (sampleMeasure S) :=
    iIndepFun_infinitePi (fun _ => measurable_id)
  have hident (i : ℕ) : IdentDistrib (fun ω : ℕ → E => ω i) (fun ω => ω 0)
      (sampleMeasure S) (sampleMeasure S) := by
    refine ⟨(hmeas i).aemeasurable, (hmeas 0).aemeasurable, ?_⟩
    exact (Measure.infinitePi_map_eval (fun _ : ℕ => multivariateGaussian 0 S) i).trans
      (Measure.infinitePi_map_eval (fun _ : ℕ => multivariateGaussian 0 S) 0).symm
  have hL2 : MemLp (fun ω : ℕ → E => ω 0) 2 (sampleMeasure S) := by
    apply (memLp_map_measure_iff aestronglyMeasurable_id (hmeas 0).aemeasurable).mp
    rw [Measure.infinitePi_map_eval]
    exact IsGaussian.memLp_two_id
  have hcov (a b : Fin 2) :
      cov[fun ω : ℕ → E => ω 0 a, fun ω => ω 0 b; sampleMeasure S] = S a b := by
    rw [← covariance_eval_multivariateGaussian hS,
      ← Measure.infinitePi_map_eval (fun _ : ℕ => multivariateGaussian 0 S) 0,
      covariance_map (by fun_prop) (by fun_prop) (hmeas 0).aemeasurable]
    rfl
  have h := bootstrap_mean_tendsto_multivariateGaussian
    hmeas hindep hident hL2
  filter_upwards [h] with ω hω
  have hmatrix : (Matrix.of fun a b =>
      cov[fun ω : ℕ → E => ω 0 a, fun ω => ω 0 b; sampleMeasure S]) = S := by
    ext a b
    exact hcov a b
  simpa only [hmatrix] using hω cosine

example : ∀ᵐ ω ∂sampleMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ), Tendsto (fun nm : ℕ × ℕ =>
      (((nm.1 + 1 : ℕ) : ℝ) ^ nm.2)⁻¹ * ∑ I : Fin nm.2 → Fin (nm.1 + 1),
        cosine (Real.sqrt nm.2 • ((nm.2 : ℝ)⁻¹ • ∑ j, ω (I j) -
          ((nm.1 + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (nm.1 + 1), ω i)))
    (atTop ×ˢ atTop) (𝓝 (∫ x, cosine x ∂multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
  gaussian_cosine_limit 1 Matrix.PosSemidef.one

example : ∀ᵐ ω ∂sampleMeasure (diagonal (fun i : Fin 2 => if i = 0 then 1 else 0)),
    Tendsto (fun nm : ℕ × ℕ =>
      (((nm.1 + 1 : ℕ) : ℝ) ^ nm.2)⁻¹ * ∑ I : Fin nm.2 → Fin (nm.1 + 1),
        cosine (Real.sqrt nm.2 • ((nm.2 : ℝ)⁻¹ • ∑ j, ω (I j) -
          ((nm.1 + 1 : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (nm.1 + 1), ω i)))
    (atTop ×ˢ atTop)
    (𝓝 (∫ x, cosine x ∂multivariateGaussian 0
      (diagonal (fun i : Fin 2 => if i = 0 then 1 else 0)))) :=
  gaussian_cosine_limit _ (posSemidef_diagonal_iff.mpr (by intro i; split_ifs <;> positivity))

end MathlibExtTest.Probability.Statistics.BootstrapBootstrapMeanTendstoMultivariateGaussian
