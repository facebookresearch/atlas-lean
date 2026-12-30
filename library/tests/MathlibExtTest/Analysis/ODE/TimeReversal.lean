/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TimeReversal

/-! # Time reversal for the scalar equation $x'=x^2$ -/

open Filter Set Topology MathlibExt.Analysis.ODE

example :
    {z | ∃ γ : ℝ → ℝ, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ x => x ^ 2) (Iic 0) ∧
      Tendsto γ atBot (𝓝 0)} =
    Neg.neg '' {z | ∃ γ : ℝ → ℝ, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ x => x ^ 2) (Ici 0) ∧
      Tendsto γ atTop (𝓝 0)} := by
  simpa using (equilibrium_and_unstableSet_eq_image (f := fun x : ℝ => x ^ 2)
    (ContinuousLinearEquiv.neg ℝ) (by simp) (p := 0) (by simp)).2
