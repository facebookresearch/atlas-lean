/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.FisherKPPWellPosedAndOptimalRadiotherapy
import DomainsTest.Biology.CancerGenomics.FisherKPPRadiotherapy
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Tactic.NormNum

/-!
# Tests for well-posedness and optimal radiotherapy

On the unit disk we test logarithmic regularity for negative growth, uniqueness
at the final time, and an optimal control with an adjoint and a switching inequality.
-/

open MeasureTheory Set Function Metric
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.FisherKPPRadiotherapy
open DomainsTest.Biology.CancerGenomics.FisherKPPRadiotherapy
open WantedExt.Biology.CancerGenomics.FisherKPPRadiotherapyWanted

namespace DomainsTest.Biology.CancerGenomics.FisherKPPWellPosedAndOptimalRadiotherapy

private noncomputable abbrev disk := ball (0 : E 2) 1

private lemma diffusion : IsAdmissibleDiffusivity disk (fun _ => 1) 1 :=
  ⟨one_pos, memLp_top_const 1, ae_of_all _ fun _ => le_rfl⟩

example : ∃ T > 0, ∃ u, IsFisherKPPWeakSolution disk (fun _ => 1) (fun _ _ => -1)
    (fun _ => 1 / 2) T u ∧ LogEntropyFinite disk (u T) ∧
    ∃ Dl, IsSpatialWeakGradient disk T (fun t r => Real.log (1 - u t r)) Dl := by
  have : IsFiniteMeasure (volume.restrict disk) :=
    isFiniteMeasure_restrict.mpr (isSmoothBoundedDomain_ball 2).isBounded.measure_lt_top.ne
  have hi : LogEntropyFinite disk (fun _ => 1 / 2) :=
    ⟨aestronglyMeasurable_const, ae_of_all _ fun _ => by norm_num, integrable_const _⟩
  have hm : MemLp (fun _ => (1 / 2 : ℝ)) 2 (volume.restrict disk) := memLp_const _
  have h := fisherKPP_wellPosed_and_optimalRadiotherapy (d := 2) (by decide) (by decide)
    (isSmoothBoundedDomain_ball 2)
  obtain ⟨T, hT, H, -⟩ := h.1 1 (lpNorm (fun _ => (1 / 2 : ℝ)) 2 (volume.restrict disk)) 1 one_pos
  obtain ⟨⟨u, hu⟩, -, -, H'⟩ := H _ (fun _ _ => -1) _ diffusion (memLp_top_const _)
    (ae_of_all _ fun _ => by norm_num) hm (ae_of_all _ fun _ => by norm_num)
    (ofReal_lpNorm hm).ge
  obtain ⟨-, hlog, -, hgrad⟩ := H' hi u hu
  exact ⟨T, hT, u, hu, hlog T ⟨hT.le, le_rfl⟩, hgrad⟩

example (u : ℝ → E 2 → ℝ) (hu : IsFisherKPPWeakSolution disk (fun _ => 1) (fun _ _ => 1)
    (fun _ => 0) 2 u) : u 2 =ᵐ[volume.restrict disk] 0 := by
  have h := fisherKPP_wellPosed_and_optimalRadiotherapy (d := 2) (by decide) (by decide)
    (isSmoothBoundedDomain_ball 2)
  have huniq := (h.2.2.1 _ 1 (fun _ _ => 1) (fun _ => 0) diffusion (memLp_top_const _)
    (ae_of_all _ fun _ => zero_le_one) MemLp.zero' (ae_of_all _ fun _ => le_rfl) 2 two_pos).2.1
  have hz := isFisherKPPWeakSolution_const measurableSet_ball
    (isSmoothBoundedDomain_ball 2).isBounded.measure_lt_top.ne
    (fun _ => 1) (fun _ _ => 1) two_pos (Or.inl rfl)
  exact huniq u _ hu hz 2 ⟨zero_le_two, le_rfl⟩

example : ∃ R u Φ, IsOptimalDose disk (fun _ => 1) 1 (fun _ => 1 / 2) 1 1
    (volume.real disk / 2) R u ∧ IsAdjointState disk (fun _ => 1) 1 R u 1 Φ ∧
    ∀ S, IsAdmissibleDose disk 1 1 (volume.real disk / 2) S →
      (∫ p in Ioo 0 1 ×ˢ disk, R p.1 p.2 * switchingFunction Φ u p.1 p.2) ≤
        ∫ p in Ioo 0 1 ×ˢ disk, S p.1 p.2 * switchingFunction Φ u p.1 p.2 := by
  have h := fisherKPP_wellPosed_and_optimalRadiotherapy (d := 2) (by decide) (by decide)
    (isSmoothBoundedDomain_ball 2)
  have hv : 0 < volume.real disk := ENNReal.toReal_pos
    (measure_ball_pos volume 0 one_pos).ne' (isSmoothBoundedDomain_ball 2).isBounded.measure_lt_top.ne
  obtain ⟨_, -, H⟩ := h.2.2.2 _ 1 1 1 (fun _ => 1 / 2) diffusion one_pos one_pos
    (memLp_top_const _) (ae_of_all _ fun _ => by norm_num)
  obtain ⟨-, ⟨R, u, ho⟩, hopt⟩ := H 1 (volume.real disk / 2) one_pos (half_pos hv)
    (by simp) (Or.inr (Or.inl le_rfl))
  obtain ⟨⟨Φ, hΦ, -⟩, hmin, -⟩ := hopt R u ho
  exact ⟨R, u, Φ, ho, hΦ, hmin Φ hΦ⟩

end DomainsTest.Biology.CancerGenomics.FisherKPPWellPosedAndOptimalRadiotherapy
