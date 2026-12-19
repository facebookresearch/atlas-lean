/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.SteindlModel

/-!
# The Steindl model with growth rate 2 and reset rate 1

With growth rate `μ = 2` and reset rate `δ = 1`, the stationary exponent is `ζ = 1/2`: the
stationary density is `p∞(x) = e^{-x/2} / 2` for `x ≥ 0`, its value at `0` is the reset flow `1/2`,
the share of log incomes above `1` is `e^{-1/2}`, and the forward equation, applied to
`e^{-x/2} / 2` through the transport condition of the stationary density, gives
`p∞' = -p∞ / 2`, as the formula does. A function that vanishes at `x = 0` is no transition.
-/

@[expose] public section

namespace DomainsTest.Economics.SteindlModel

open MeasureTheory Set Real ProbabilityTheory Domains.Economics.SteindlModel

-- The stationary density at `0` is the reset flow `δ / μ = 1/2`, by the reset-flow condition of
-- the time-independent transition.
example : exponentialPDFReal (1 / 2) 0 = 1 / 2 :=
  (stationaryDensity_spec (μ := 2) (δ := 1) two_pos one_pos).2.1.2.2.2.2.2.1 1 one_pos

-- The share of log incomes above `1`, that of incomes above `e`, is `e^{-1/2}`.
example : ∫ x in Ici 1, exponentialPDFReal (1 / 2) x = exp (-(1 / 2)) := by
  have h := (stationaryDensity_spec (μ := 2) (δ := 1) two_pos one_pos).2.2.2 (exp 1)
    (one_le_exp zero_le_one)
  rw [log_exp, exp_one_rpow] at h
  rw [h]

-- The forward equation of `transport_iff_forwardEquation`, applied to `e^{-x/2} / 2`, which agrees
-- with the stationary density on `[0, ∞)` and so satisfies its transport condition by
-- `stationaryDensity_spec`, gives its derivative.
example : deriv (fun x : ℝ => 1 / 2 * exp (-(1 / 2 * x))) 1 =
    -(1 / 2) * (1 / 2 * exp (-(1 / 2 * 1))) := by
  have hdiff : Differentiable ℝ
      (Function.uncurry fun x (_ : ℝ) => (1 : ℝ) / 2 * exp (-(1 / 2 * x))) := by
    fun_prop
  have hpdf : ∀ x : ℝ, 0 ≤ x → exponentialPDFReal (1 / 2) x = 1 / 2 * exp (-(1 / 2 * x)) :=
    fun x hx => by simp [exponentialPDFReal, gammaPDFReal, hx]
  have htrans : ∀ x : ℝ, 0 ≤ x → ∀ t : ℝ, 0 ≤ t → ∀ s : ℝ, 0 ≤ s →
      (1 : ℝ) / 2 * exp (-(1 / 2 * (x + 2 * s))) = exp (-1 * s) * (1 / 2 * exp (-(1 / 2 * x))) :=
    fun x hx t ht s hs => by
      have h := (stationaryDensity_spec (μ := 2) (δ := 1) two_pos one_pos).2.1.2.2.2.2.2.2 x hx t
        ht s hs
      rw [← hpdf x hx, ← hpdf (x + 2 * s) (by positivity)]
      exact h
  have hfe := (transport_iff_forwardEquation (p := fun x (_ : ℝ) => (1 : ℝ) / 2 *
    exp (-(1 / 2 * x))) (δ := 1) two_pos hdiff.continuous.continuousOn
      fun x _ t _ => hdiff (x, t)).1 htrans 1 one_pos 1 one_pos
  simp only [deriv_const'] at hfe
  linarith

-- A function that vanishes at `x = 0` is not a transition: the reset flow `δ / μ` is positive.
example (p₀ : ℝ → ℝ) : ¬ IsTransition 2 1 p₀ fun _ _ => 0 := by
  rintro ⟨-, -, -, -, -, hreset, -⟩
  have := hreset 1 one_pos
  norm_num at this

end DomainsTest.Economics.SteindlModel
