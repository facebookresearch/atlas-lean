/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.NonlocalTherapyAdjoint.Terminal
import DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy

/-!
# Tests for the nonlocal adjoint

On the unit disc with the Gaussian interaction and the constant zero-control state,
compare any adjoint with the explicit zero adjoint for the problem without tracking
costs. With unit tracking weights, check existence and both nonzero terminal values.
-/

open MeasureTheory
open Domains.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open DomainsTest.Biology.CancerGenomics.NonlocalCahnHilliardTherapy
open WantedExt.Biology.CancerGenomics.NonlocalCahnHilliardTherapyWanted

namespace DomainsTest.Biology.CancerGenomics.NonlocalTherapyAdjoint

local notation "X" => EuclideanSpace ℝ (Fin 2)

private theorem compatible : (model 0).IsCompatibleH2 (fun _ => 1 / 2) (fun _ => -3 / 8)
    (fun _ => 0) (fun _ _ => 0) (fun _ => 0) (fun _ _ => 0) := by
  refine ⟨isW2With_const _, isW2With_const _, zeroNormalGreen, fun _ => 0, fun _ _ => 0, ?_,
    zeroNormalGreen⟩
  rw [chemicalPotential_const]
  exact isW2With_const _

example (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X)
    (h : controlCostProblem.IsAdjointSolution (model 0) (fun _ _ => 0) (fun _ _ => 1 / 2)
      (fun _ _ => -3 / 8) (fun _ _ => -3 / 8) p r Dp Dr) :
    ∀ᵐ z ∂(cylinder (model 0).Ω (model 0).T), p z.1 z.2 = 0 ∧ r z.1 z.2 = 0 := by
  have hb := B_hypotheses 0
  have hc := problem_hypotheses 0
  have hs := exists_unique_adjoint (model 0) discρ (.inl rfl) disc_isC2Domain zero_lt_one
    (standingHypotheses le_rfl zero_lt_one) hb.1 hb.2.1 rfl controlCostProblem
    controlCostProblem_C1 hc.2.1 hc.2.2 hb.2.2.2.2 compatible zero_mem_Uad zero_mem_Vad
    strongSolution_zeroControl
  exact hs.2 p r _ _ Dp Dr _ _ h adjointSolution_zero

example : ∃ (p r : ℝ → X → ℝ) (Dp Dr : ℝ → X → X),
    problem.IsAdjointSolution (model 0) (fun _ _ => 0) (fun _ _ => 1 / 2)
      (fun _ _ => -3 / 8) (fun _ _ => -3 / 8) p r Dp Dr ∧
    (∀ᵐ x ∂(volume.restrict (model 0).Ω), p (model 0).T x = 1 / 2) ∧
      ∀ᵐ x ∂(volume.restrict (model 0).Ω), r (model 0).T x = -3 / 8 := by
  have hb := B_hypotheses 0
  have hc := problem_hypotheses 0
  have hs := exists_unique_adjoint (model 0) discρ (.inl rfl) disc_isC2Domain zero_lt_one
    (standingHypotheses le_rfl zero_lt_one) hb.1 hb.2.1 rfl problem
    hc.1 hc.2.1 hc.2.2 hb.2.2.2.2 compatible zero_mem_Uad zero_mem_Vad strongSolution_zeroControl
  obtain ⟨p, r, Dp, Dr, h⟩ := hs.1
  refine ⟨p, r, Dp, Dr, h, ?_, ?_⟩
  · filter_upwards [h.2.2.2.2.1] with x hx
    simpa [problem, constField] using hx
  · filter_upwards [h.2.2.2.2.2] with x hx
    simpa [problem, constField] using hx

end DomainsTest.Biology.CancerGenomics.NonlocalTherapyAdjoint
