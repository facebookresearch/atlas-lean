/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Complex.TwoDiscEstimatesQuartic
import Mathlib.Tactic.NormNum

/-!
# Tests for the two disc estimates of a quartic

The divisor of `z ↦ z ^ 3` adds up to `3` on the open unit disc, which holds the triple root, and
to `0` on the outside of the closed unit disc, which holds no root. The quartic's two zeros in the
open unit disc and its four zeros in all leave exactly two zeros of norm at least `1`.
-/

open Polynomial Metric

namespace TwoDiscEstimatesQuarticTests

example : ∑ᶠ z, MeromorphicOn.divisor (fun w => (X ^ 3 : ℂ[X]).eval w) (ball (0 : ℂ) 1) z = 3 := by
  classical
  rw [finsum_divisor_eval_eq_card_roots_filter (pow_ne_zero 3 X_ne_zero), roots_X_pow,
    Multiset.filter_nsmul, Multiset.filter_singleton]
  simp

example :
    ∑ᶠ z, MeromorphicOn.divisor (fun w => (X ^ 3 : ℂ[X]).eval w) {z : ℂ | 1 < ‖z‖} z = 0 := by
  classical
  rw [finsum_divisor_eval_eq_card_roots_filter (pow_ne_zero 3 X_ne_zero), roots_X_pow,
    Multiset.filter_nsmul, Multiset.filter_singleton]
  simp

/-- Two of the quartic's four zeros have norm at least `1`. -/
example : ((X ^ 4 + C 12 * X ^ 3 + C 24 * X ^ 2 + C 4 * X + C 6 : ℂ[X]).roots.filter
    (fun z : ℂ => ¬ ‖z‖ < 1)).card = 2 := by
  obtain ⟨hin, hall, -⟩ :=
    MathlibExt.Analysis.Complex.TwoDiscEstimatesQuartic.two_zeros_in_unit_disc_and_outer_radius
  have h := congrArg Multiset.card
    (Multiset.filter_add_not (fun z : ℂ => ‖z‖ < 1)
      (X ^ 4 + C 12 * X ^ 3 + C 24 * X ^ 2 + C 4 * X + C 6 : ℂ[X]).roots)
  rw [Multiset.card_add] at h
  omega

end TwoDiscEstimatesQuarticTests
