/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.KLMixtureDerivatives

open InformationTheory MeasureTheory Set

-- A constant mixture path is a valid path even when the common finite law has missing atoms.
example (p : PMF Bool) : HasDerivWithinAt
    (fun _ : ℝ => (klDiv p.toMeasure p.toMeasure).toReal) 0 (Icc 0 (1/2)) 0 :=
  (kl_mixture_directional_derivatives p p (fun _ => p) (by simp)).1 (fun _ h => h)

-- In the singular direction the reverse derivative is one, not zero.
example (r : ℝ → PMF Bool)
    (hr : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∀ a, (r t a).toReal =
      (PMF.pure false a).toReal + t * ((PMF.pure true a).toReal - (PMF.pure false a).toReal)) :
    HasDerivWithinAt (fun t => (klDiv (PMF.pure false).toMeasure (r t).toMeasure).toReal)
      1 (Icc 0 (1 / 2)) 0 := by
  simpa [Fintype.sum_bool, PMF.pure_apply] using
    (kl_mixture_directional_derivatives (PMF.pure true) (PMF.pure false) r hr).2.1
