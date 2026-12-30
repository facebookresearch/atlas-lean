/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PhyslibExt.Particles.StandardModel.OneLoopBetaCoefficient

/-!
# Leading-order effective strong coupling

The fixed-flavor one-loop running coupling of QCD, as a function of the squared momentum.

## i. Overview

For a number `n_f` of quark flavors and a scale `Λ > 0`, the one-loop coupling is
`α_s(s) = 1 / (b₀(n_f) log (s / Λ²))` at every squared momentum `s > Λ²`, where
`b₀(n_f) = (33 - 2 n_f) / (12 π)`.

## ii. Key results

- `leadingOrderStrongCoupling`: the coupling as a real-valued function on `(Λ², ∞)`.
- `leadingOrderStrongCoupling_denominator_ne_zero`: the denominator is never zero.
- `leadingOrderStrongCoupling_eq`: the form `12 π / ((33 - 2 n_f) log (s / Λ²))`.

## iii. Table of contents

- A. The coupling and its denominator

## iv. References

- [J. Huston, K. Rabbertz and G. Zanderighi, *Quantum Chromodynamics* (Section 9.1.1, Eq. (9.3)
  and the one-loop solution that follows Eq. (9.4))][huston2024qcd] (not read; unverified).
-/

@[expose] public section

namespace PhyslibExt.Particles.StandardModel

open WantedExt.Physics

/-! ## A. The coupling and its denominator -/

/-- **Leading-order effective strong coupling.** Let `n_f : ℕ` be a number of quark flavors, zero
allowed, and let `Λ > 0`. The fixed-flavor one-loop coupling of QCD is the real-valued function of
the squared momentum `s > Λ ^ 2` given by `α_s(s) = 1 / (b₀(n_f) * log (s / Λ ^ 2))`, where
`b₀(n_f) = (33 - 2 * n_f) / (12 * π)` is the one-loop beta coefficient for three colors and `log`
is the natural logarithm. The coupling at a momentum `Q > Λ` is the value at `s = Q ^ 2`. Its domain
is the open ray `(Λ ^ 2, ∞)`, so no value is assigned at the pole `s = Λ ^ 2` or below it.

Source: [J. Huston, K. Rabbertz and G. Zanderighi, *Quantum Chromodynamics* (Section 9.1.1,
Eq. (9.3) and the one-loop solution that follows Eq. (9.4))][huston2024qcd] (not read;
unverified). -/
noncomputable def leadingOrderStrongCoupling (n_f : ℕ) (Λ : Set.Ioi (0 : ℝ))
    (s : Set.Ioi ((Λ : ℝ) ^ 2)) : ℝ :=
  1 / ((one_loop_beta_coefficient_three_colors n_f).val * Real.log (s / (Λ : ℝ) ^ 2))

lemma leadingOrderStrongCoupling_log_pos (Λ : Set.Ioi (0 : ℝ)) (s : Set.Ioi ((Λ : ℝ) ^ 2)) :
    0 < Real.log (s / (Λ : ℝ) ^ 2) :=
  Real.log_pos ((one_lt_div (pow_pos Λ.2 2)).2 s.2)

lemma leadingOrderStrongCoupling_denominator_ne_zero (n_f : ℕ) (Λ : Set.Ioi (0 : ℝ))
    (s : Set.Ioi ((Λ : ℝ) ^ 2)) :
    (one_loop_beta_coefficient_three_colors n_f).val * Real.log (s / (Λ : ℝ) ^ 2) ≠ 0 := by
  refine mul_ne_zero ?_ (leadingOrderStrongCoupling_log_pos Λ s).ne'
  rw [(one_loop_beta_coefficient_three_colors n_f).property]
  refine div_ne_zero (sub_ne_zero.2 fun h => ?_) (by positivity)
  have : 33 = 2 * n_f := by exact_mod_cast h
  omega

lemma leadingOrderStrongCoupling_eq (n_f : ℕ) (Λ : Set.Ioi (0 : ℝ))
    (s : Set.Ioi ((Λ : ℝ) ^ 2)) :
    leadingOrderStrongCoupling n_f Λ s =
      12 * Real.pi / ((33 - 2 * (n_f : ℝ)) * Real.log (s / (Λ : ℝ) ^ 2)) := by
  rw [leadingOrderStrongCoupling, (one_loop_beta_coefficient_three_colors n_f).property,
    div_mul_eq_mul_div, one_div_div]

end PhyslibExt.Particles.StandardModel
