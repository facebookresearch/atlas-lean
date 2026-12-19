/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Planck radiative feedback parameter

The negative temperature derivative of outgoing longwave radiation at a reference climate, with
the rest of the atmospheric and surface state held fixed.
-/

namespace WantedExt.EarthScience

/-- The **Planck radiative feedback parameter** at a reference climate `(T_s, x)` is the real
value `λ_P` defined by `λ_P = -deriv (fun T => OLR T x) T_s`, the negative temperature
partial derivative of outgoing longwave radiation with the atmospheric and surface state
`x : Fin n → ℝ` held fixed. The temperature coordinate represents vertically uniform warming
of the surface and troposphere with all other radiative constituents held fixed.

Here `T_s > 0`, the net downward top-of-atmosphere flux is
`N(T, y) = F_SW(T, y) - OLR(T, y)`, and both temperature slices `T ↦ N(T, x)` and
`T ↦ OLR(T, x)` are differentiable at `T_s`. Differentiability of the outgoing-longwave
slice is explicit so that `deriv` denotes its actual derivative.

Sources: G. Roe, *Feedbacks, timescales, and seeing red*, Annual Review of Earth and
Planetary Sciences 37 (2009), 93–115, Section 2,
[doi:10.1146/annurev.earth.061008.134734](https://doi.org/10.1146/annurev.earth.061008.134734);
B. J. Soden and I. M. Held, *An assessment of climate feedbacks in coupled ocean–atmosphere
models*, Journal of Climate 19(14) (2006), 3354–3360, Section 2,
[doi:10.1175/JCLI3799.1](https://doi.org/10.1175/JCLI3799.1). -/
@[expose] public noncomputable def planck_radiative_feedback_parameter (n : ℕ)
    (F_SW OLR : ℝ → (Fin n → ℝ) → ℝ) (T_s : ℝ) (x : Fin n → ℝ) (hT_s : 0 < T_s)
    (hN : DifferentiableAt ℝ (fun T => F_SW T x - OLR T x) T_s)
    (hOLR : DifferentiableAt ℝ (fun T => OLR T x) T_s) :
    {lamP : ℝ // lamP = -deriv (fun T => OLR T x) T_s} :=
  ⟨-deriv (fun T => OLR T x) T_s, rfl⟩

end WantedExt.EarthScience
