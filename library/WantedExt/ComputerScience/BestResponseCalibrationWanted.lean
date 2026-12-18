/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.GameTheory.Regret
public import Mathlib.Data.Finset.Card

open scoped BigOperators

namespace MathlibExt.GameTheory.Regret

open scoped Classical in
/-- Best responding to binary forecasts with a fixed selector on a finite nonempty action set
has total swap regret at most twice the unnormalized ℓ₁ calibration error. The sum runs over
distinct observed forecast values; its two counts are the number of positive outcomes and the
number of rounds at that value. Deterministic play is represented by `Pi.single`, and utilities
are converted to losses by `1 - u`.

Source: R. Kleinberg, R. Paes Leme, J. Schneider, and Y. Teng, *U-Calibration: Forecasting for an
Unknown Agent*, COLT (2023), arXiv:2307.00168, Theorem 12. Rescaling its utilities from `[-1, 1]`
to `[0, 1]` halves regret and changes the constant from `4` to `2`. See also D. P. Foster and
R. V. Vohra, *Calibrated Learning and Correlated Equilibrium*, Games and Economic Behavior 21
(1997). -/
public theorem_wanted swapRegret_bestResponse_le_two_mul_calibrationError
    {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] {T : ℕ}
    (y : Fin T → Bool) (p : Fin T → ℝ) (u : A → Bool → ℝ) (best : ℝ → A)
    (hp : ∀ t, p t ∈ Set.Icc 0 1) (hu : ∀ a b, u a b ∈ Set.Icc 0 1)
    (hbest : ∀ v ∈ Finset.univ.image p, ∀ a,
      v * u a true + (1 - v) * u a false ≤
        v * u (best v) true + (1 - v) * u (best v) false) :
    swapRegret (fun t => Pi.single (best (p t)) 1) (fun t a => 1 - u a (y t)) ≤
      2 * ∑ v ∈ Finset.univ.image p,
        |((Finset.univ.filter fun t => p t = v ∧ y t = true).card : ℝ) -
          v * ((Finset.univ.filter fun t => p t = v).card : ℝ)|

end MathlibExt.GameTheory.Regret
