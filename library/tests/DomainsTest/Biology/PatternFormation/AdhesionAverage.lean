/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PatternFormation.AdhesionAverage
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! # A constant density with a jump at the boundary of a disk -/

open MeasureTheory Metric Set KineticAdhesion
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E partialDeriv)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)

-- The zero extension is discontinuous, but the interior velocity vanishes.
example (F : ℝ → ℝ) (hF : ContinuousOn F (Icc 0 1)) :
    let Ω := ball (0 : E 2) 2
    adhesionVelocity 1 F (Ω.indicator fun _ => 1) =ᵐ[volume.restrict
      {x ∈ Ω | 1 < infDist x (frontier Ω)}] 0 := by
  intro Ω
  have h (i : Fin 2) : IsWeakPartialDerivOn Ω i (fun _ => 1) (fun _ => 0) := by
    intro ψ hψ
    have hi := (hψ.1.continuous_fderiv (by simp)).clm_apply
      (continuous_const (y := EuclideanSpace.single i (1 : ℝ)))
    have hd : Integrable (fun x => fderiv ℝ ψ x (EuclideanSpace.single i 1)) :=
      hi.integrable_of_hasCompactSupport (hψ.2.1.fderiv_apply ℝ _)
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => by
      simp [partialDeriv, fderiv_of_notMem_tsupport ℝ (mt (@hψ.2.2 x) hx)]]
    simpa [partialDeriv] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (μ := volume) (f := fun _ => (1 : ℝ)) (g := ψ) (v := EuclideanSpace.single i 1)
      (by simp) (by simpa only [one_mul] using hd)
      (by simpa using hψ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hψ.2.1)
      (fun _ _ => differentiableAt_const _) (fun x _ => hψ.1.differentiable (by simp) x)
  have hu : IntegrableOn (fun _ => (1 : ℝ)) Ω := integrableOn_const measure_ball_lt_top.ne
  have hw : IntegrableOn (fun _ => (0 : E 2)) Ω := integrableOn_zero
  refine (adhesionVelocity_eq_average_gradient isOpen_ball zero_lt_one hF hu hw h).trans ?_
  filter_upwards with x
  simp [adhesionAverage]
