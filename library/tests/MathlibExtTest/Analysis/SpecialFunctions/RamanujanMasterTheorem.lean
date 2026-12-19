/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.RamanujanMasterTheorem
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Constant coefficients in Ramanujan's master theorem

The constant interpolation `φ = 1` gives the usual Gamma integral, with the
negative sign in the exponential generating function.
-/

open Complex MeasureTheory Set

example (s : ℂ) (hs : 0 < s.re) :
    (∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) * cexp (-(x : ℂ))) = Gamma s := by
  have h := MetaMathlibExt.Ramanujan_master_theorem (fun _ => 1) (fun x => cexp (-(x : ℂ)))
    (s.re / 2) (s.re + 1) s (half_pos hs) (by linarith) ⟨half_lt_self hs, by linarith⟩
    analyticOn_const ⟨1, one_pos, 0, Real.pi_pos, fun _ _ _ => by simp⟩ (fun x _ => by
      simpa only [one_mul, ← Complex.exp_eq_exp_ℂ] using
        NormedSpace.expSeries_div_hasSum_exp (-(x : ℂ)))
    (by
      have hconv := GammaIntegral_convergent hs
      refine hconv.congr_fun (fun x _ => ?_) measurableSet_Ioi
      simp [Complex.ofReal_exp, mul_comm])
  simpa using h
