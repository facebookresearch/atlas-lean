/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.EmpiricalTransport
import MathlibExt.Analysis.PDE.KineticRelaxationMoments
import MathlibExt.Analysis.PDE.ParabolicScaling
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests of kinetic moments, parabolic scaling, and empirical transport -/

open MeasureTheory Metric KineticRelaxation Filter Topology
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

-- In three dimensions a homogeneous quadratic test retains 3/5 of its angular moment.
example (q : sphere (0 : E 3) 1 → ℝ) :
    turningAverage q (fun v => v 0 * v 1) = (3 / 5 : ℝ) * angularMoment q (fun v => v 0 * v 1) := by
  convert turningAverage_homogeneous (d := 3) (by decide) q (fun v => v 0 * v 1) 2
    (by intros; simp; ring) using 1
  norm_num

-- With a = 2 and an isotropic second angular moment 1/3, the stress is u/25, not u/15.
example (q : sphere (0 : E 3) 1 → ℝ) (c : E 3 → ℝ)
    (hq : angularMoment q (fun v => v 0 * v 0) = 1 / 3)
    (h : relaxationMoment 2 q c (fun v => v 0 * v 0) = 0) :
    velocityMoment c (fun v => v 0 * v 0) = velocityMoment c 1 / 25 := by
  rw [equilibrium_secondMoment (d := 3) (by decide) (by norm_num : (0 : ℝ) < 2) 0 0 h, hq]
  ring

-- A single particle feels no pair force even when K(z,z) = w is nonzero.
open MathlibExt.Probability.SampleEmpiricalMeasure in
example (w : E 1) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ∫ x, x 0 ∂(sampleEmpiricalMeasure (fun _ => s • w) 1 : Measure (E 1)))
      (w 0) t := by
  let Z (_ : ℕ) (s : ℝ) := s • w
  have hz (i : ℕ) (hi : i ∈ Finset.range 1) : HasDerivAt (Z i)
      (((1 : ℕ) : ℝ)⁻¹ • (∑ _j ∈ (Finset.range 1).erase i, w) + w) t := by
    have hi0 : i = 0 := by simpa using hi
    subst i
    simpa [Z] using (hasDerivAt_id t).smul_const w
  have hμ (s : ℝ) : (sampleEmpiricalMeasure (fun i => Z i s) 1 : Measure (E 1)) =
      Measure.dirac (s • w) := by
    rw [toMeasure_sampleEmpiricalMeasure _ (by decide)]
    simp [Z]
  have h := EmpiricalTransport.hasDerivAt_empiricalTransport (n := 1) (by decide) t Z
    (fun _ _ => w) (fun _ => w) (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hz
    (fun _ _ => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).differentiableAt)
  change HasDerivAt (fun s => ∫ x : E 1, x 0 ∂(sampleEmpiricalMeasure (fun i => Z i s) 1 :
    Measure (E 1))) (w 0) t
  simp only [hμ, integral_dirac] at h ⊢
  rw [ContinuousLinearMap.fderiv] at h
  simpa using h

-- A nonzero first-order flux survives even though the zeroth relaxation is zero.
example : Tendsto (fun e : ℝ => -(e ^ 2 - 3 * e) / e) (𝓝[>] 0) (𝓝 3) := by
  apply (ParabolicScaling.balanceCoefficients (fun _ => 1) (fun e => e ^ 2 - 3 * e)
    (fun _ => 3) tendsto_const_nhds _ tendsto_const_nhds _).2
  · exact ((continuous_id.pow 2).sub (continuous_const.mul continuous_id)).continuousAt.tendsto
      |>.mono_left nhdsWithin_le_nhds
  · filter_upwards with e
    ring
