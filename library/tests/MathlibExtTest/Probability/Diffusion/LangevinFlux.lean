/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Diffusion.LangevinFlux

open MathlibExt.Probability.FokkerPlanck

-- A constant positive density does not remove the derivative of a variable diffusivity.
example {p : ℕ} (V : (Fin p → ℝ) → Matrix (Fin p) (Fin p) ℝ) (x b : Fin p → ℝ)
    (hV : ∀ i j, DifferentiableAt ℝ (fun y => V y i j) x) :
    (∀ i, b i - (∑ j, pderiv j (fun y => V y i j) x) / 2 = 0) ↔
      ∀ i, b i = (∑ j, pderiv j (fun y => V y i j) x) / 2 := by
  simpa [pderiv] using zeroFlux_iff_scoreDrift (fun _ => 1) V x b zero_lt_one
    (differentiableAt_const 1) hV
