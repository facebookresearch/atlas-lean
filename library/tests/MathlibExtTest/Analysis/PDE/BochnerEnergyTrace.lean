/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.PDE.BochnerEnergyTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.OpenPos

/-! # Tests of the weak derivative and endpoint trace -/

open MeasureTheory Set
open MathlibExt.Analysis.PDE.BochnerEnergyTrace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace MathlibExtTest.Analysis.PDE.BochnerEnergyTrace

variable {n : ℕ} (U : TopologicalSpace.Opens (E n)) {T : ℝ}

-- A time-independent spatial profile has zero weak derivative, without any time boundary data.
example (hT : 0 < T) (v : V U) : weakTime U T (fun _ => v) 0 := by
  intro ψ hψ _ hs
  have h0 : ψ 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).1
  have h1 : ψ T = 0 := image_eq_zero_of_notMem_tsupport fun h => lt_irrefl _ (hs h).2
  obtain ⟨hd, hc⟩ := contDiff_infty_iff_deriv.mp hψ
  rw [integral_smul_const, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hT.le,
    intervalIntegral.integral_deriv_eq_sub (fun t _ => hd t) (hc.continuous.intervalIntegrable _ _)]
  simp [h0, h1]

-- Even a representative changed at both endpoints recovers the stationary initial and final data.
example (hT : 0 < T) (v : V U) (u : ℝ → V U) (g : ℝ → D U)
    (hu : u =ᵐ[volume.restrict (Ioo 0 T)] fun _ => v)
    (hg : MemLp g 2 (volume.restrict (Ioo 0 T))) (hw : weakTime U T u g) :
    ∃ w : ℝ → H U, ContinuousOn w (Icc 0 T) ∧ w 0 = inc U v ∧ w T = inc U v := by
  obtain ⟨_, _, h⟩ := bochnerEnergyTrace T hT
  obtain ⟨w, hc, he, _⟩ := h U u g ((memLp_const v).ae_eq hu.symm) hg hw
  have hconst : EqOn w (fun _ => inc U v) (Icc 0 T) := by
    apply Measure.eqOn_Icc_of_ae_eq volume hT.ne _ hc continuousOn_const
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    exact he.trans (hu.fun_comp (inc U))
  exact ⟨w, hc, hconst (left_mem_Icc.mpr hT.le), hconst (right_mem_Icc.mpr hT.le)⟩

end MathlibExtTest.Analysis.PDE.BochnerEnergyTrace
