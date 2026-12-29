/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Calculus.MonotonePhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv

open Set Complex

-- Constant negative phase derivative: the estimate depends on the absolute separation.
example {t : ℝ} (ht : t < 0) :
    ‖∫ x in (0 : ℝ)..1, cexp (↑(t * x) * I) * I‖ ≤ 5 / |t| := by
  let z (x : ℝ) := cexp (↑(t * x) * I)
  have hdz (x : ℝ) : HasDerivAt z (z x * (t * I)) x := by
    simpa [z] using ((((hasDerivAt_id' x).const_mul t).ofReal_comp).mul_const I).cexp
  have hz : Continuous z := continuous_iff_continuousAt.mpr fun x ↦ (hdz x).continuousAt
  simpa [z, show (4 : ℝ) + 1 = 5 by norm_num] using
    intervalIntegral.norm_integral_le_of_monotone_factor
    (a := 0) (b := 1) (M := 1) (H := fun _ ↦ t) (H' := fun _ ↦ 0)
    (A := fun _ ↦ 1) (A' := fun _ ↦ 0) (f := fun x ↦ z x * I)
    (z := z) (z' := fun x ↦ z x * (t * I)) zero_le_one (abs_pos.mpr ht.ne)
    (fun x _ ↦ hasDerivAt_const x t) continuousOn_const (Or.inl fun _ _ ↦ le_rfl)
    (fun _ _ ↦ le_rfl) (fun x _ ↦ hasDerivAt_const x 1) continuousOn_const
    (by simp) (by simp) (fun x _ ↦ hdz x) (hz.mul_const _).continuousOn
    (fun x _ ↦ norm_exp_ofReal_mul_I _) (fun x _ ↦ by ring)

-- The sublevel interval can meet the lower endpoint.
example {f : ℝ → ℂ} {B C : ℝ} (hB : 0 < B) (hC : 0 ≤ C) (hf : Continuous f)
    (hm : ∀ x ∈ Icc (0 : ℝ) 1, ‖f x‖ ≤ 1)
    (hout : ∀ u v : ℝ, B ≤ u → u ≤ v → v ≤ 1 → ‖∫ x in u..v, f x‖ ≤ C) :
    ‖∫ x in (0 : ℝ)..1, f x‖ ≤ 2 * C + 4 * B := by
  simpa using intervalIntegral.norm_integral_le_of_factor_deriv (H := id) (H' := fun _ ↦ 1)
    zero_le_one hB zero_lt_one hC (fun x _ ↦ hasDerivAt_id x) (fun _ _ ↦ by simp)
    hf.continuousOn hm (fun u v hu huv hv h ↦ hout u v
      (by simpa [abs_of_nonneg hu] using h u (left_mem_Icc.mpr huv)) huv hv)
