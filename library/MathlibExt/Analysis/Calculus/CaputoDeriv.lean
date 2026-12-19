/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Caputo derivative of order in `(0, 1]` with lower terminal `0` -/

@[expose] public noncomputable section

namespace MetaMathlibExt

open MeasureTheory

/-- **Caputo derivative of order u with 0 < u ≤ 1.** For `0 < t`, `HasCaputoDerivAt u f v t` says
`v` is the Caputo derivative of order `u` of `f` at `t`, with lower terminal `0`: for
`0 < u < 1`, `f` is differentiable on `(0, t)`, `ξ ↦ (t - ξ)^(-u) * f'(ξ)` is integrable on
`[0, t]` and `v = Γ(1 - u)⁻¹ * ∫₀ᵗ (t - ξ)^(-u) * f'(ξ) dξ`; for `u = 1`, `v = f'(t)`. The value
`f 0` does not enter.

Source: Vatsal VH, Jha BK, Singh TP, "To study the effect of ER flux with buffer on the neuronal
calcium", The European Physical Journal Plus 138 (2023),
https://doi.org/10.1140/epjp/s13360-023-04077-z, Eq. (3) with `n = 1`. -/
def HasCaputoDerivAt (u : ℝ) (f : ℝ → ℝ) (v t : ℝ) : Prop :=
  0 < t ∧
    if u = 1 then HasDerivAt f v t
    else 0 < u ∧ u < 1 ∧
      DifferentiableOn ℝ f (Set.Ioo 0 t) ∧
      IntervalIntegrable (fun ξ => (t - ξ) ^ (-u) * deriv f ξ) volume 0 t ∧
      (1 / Real.Gamma (1 - u)) *
        (∫ ξ in (0 : ℝ)..t, (t - ξ) ^ (-u) * deriv f ξ) = v

end MetaMathlibExt
