/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Order.Interval.Set.OrdConnected
public import PhyslibExt.ClassicalMechanics.ScalarField.EnergyCurrent

/-! # Energy balance for a real scalar field on a finite interval -/

open Set
open PhyslibExt.ClassicalMechanics.ScalarField

namespace WantedExt.Physics

/-- **Energy balance for a real scalar field on a finite interval.** Let `a < b`, let `I` be
an open, order-connected time interval, and let `c > 0` and `ω₀ : ℝ`. Suppose `φ` is jointly
`C²` on an open set `U` containing `I × [a, b]` and satisfies
`φ_tt - c² φ_xx + ω₀² φ = 0` on `U`. Coordinate partials are the Fréchet derivative applied
to `(1, 0)` and `(0, 1)`, respectively, with second partials obtained by repeating this operation.
For `L(u, v, w) = (v² - c² w² - ω₀² u²) / 2`, let `(e, j)` be the existing canonical
`timeTranslationCurrent φ L`. On `U`, its components satisfy
`e = (φ_t² + c² φ_x² + ω₀² φ²) / 2`, `j = -c² φ_t φ_x`, and `∂ₜe + ∂ₓj = 0`.
The energy `E(t) = ∫ x in a..b, e(t, x)` is differentiable at every `t ∈ I`, with
`E'(t) = j(t, a) - j(t, b)`. No boundary condition is assumed. Positive `j` points to the
right, so the outward flux at the left endpoint is `-j(t, a)`.

Source: David Tong, *Classical Field Theory*, §1.1.1, Eqs. (1.10)–(1.15);
§1.3.2, Eqs. (1.43)–(1.47); §1.3.1, Eqs. (1.34)–(1.35),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html.
The finite-interval balance is the one-dimensional specialization of the finite-volume flux law
(1.35) for this energy current. -/
public theorem_wanted scalar_field_energy_balance
    (a b : ℝ) (hab : a < b) (I : Set ℝ) (hI : IsOpen I)
    (hInterval : I.OrdConnected) (c ω₀ : ℝ) (hc : 0 < c)
    (φ : ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ)) (hU : IsOpen U)
    (hRegion : I ×ˢ Icc a b ⊆ U) (hφ : ContDiffOn ℝ 2 φ U)
    (hEL : ∀ p ∈ U,
      fderiv ℝ (fun q => fderiv ℝ φ q (1, 0)) p (1, 0) -
        c ^ 2 * fderiv ℝ (fun q => fderiv ℝ φ q (0, 1)) p (0, 1) +
        ω₀ ^ 2 * φ p = 0) :
    let φt : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (1, 0)
    let φx : ℝ × ℝ → ℝ := fun p => fderiv ℝ φ p (0, 1)
    let L : ℝ × ℝ × ℝ → ℝ :=
      fun z => (z.2.1 ^ 2 - c ^ 2 * z.2.2 ^ 2 - ω₀ ^ 2 * z.1 ^ 2) / 2
    let e : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).1
    let j : ℝ × ℝ → ℝ := fun p => (timeTranslationCurrent φ L p).2
    let E : ℝ → ℝ := fun t => ∫ x in a..b, e (t, x)
    (∀ p ∈ U,
      e p = (φt p ^ 2 + c ^ 2 * φx p ^ 2 + ω₀ ^ 2 * φ p ^ 2) / 2 ∧
      j p = -(c ^ 2) * φt p * φx p ∧
      fderiv ℝ e p (1, 0) + fderiv ℝ j p (0, 1) = 0) ∧
    ∀ t ∈ I, HasDerivAt E (j (t, a) - j (t, b)) t

end WantedExt.Physics
