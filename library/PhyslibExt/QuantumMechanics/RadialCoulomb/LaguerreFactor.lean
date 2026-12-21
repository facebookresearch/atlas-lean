/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibAlpha.Mathematics.SpecialFunctions.Laguerre

/-!
# Laguerre factor of a radial Coulomb state

## i. Overview

We use a level index starting at zero and keep the polynomial variable unscaled. Physlib's
`PhyslibAlpha.laguerre` supplies the finite sum with its factorial and binomial coefficients.

## ii. Key results

- `RadialCoulomb.laguerreFactor` selects the two Laguerre indices from the state.
- `RadialCoulomb.laguerreFactor_coeff_zero` gives the normalization at the origin.

## iii. Table of contents

- A. State indices and normalization

## iv. References

- [G. Teschl, *Mathematical Methods in Quantum Mechanics*
  (2nd ed., §10.4, pp. 267–268, (10.59)–(10.61) and (10.66))][teschl2014quantum].
-/

@[expose] public section

namespace RadialCoulomb

open Polynomial

/-! ## A. State indices and normalization -/

/-- The level index `n` in Teschl's Theorem 10.10 starts at zero. For Coulomb coupling `γ > 0`,
(10.64) labels the level of energy `-(γ / (2 * (n + 1)))²` by `n`, so its principal quantum
number is `ν = n + 1`. For a natural orbital index `ℓ ≤ n`, put `s = n - ℓ = ν - ℓ - 1`
and `k = 2 * ℓ + 1`. The bound on `ℓ` restricts the states despite total natural subtraction.

The real polynomial `L_s^(k)` sums `((-1)^i / i!) * choose (s + k) (s - i) * X^i` from
`i = 0` through `s`. Its variable `X` is unscaled here; the radial function in (10.66)
evaluates the polynomial at `γ * r / (n + 1)`.

Source: [G. Teschl, *Mathematical Methods in Quantum Mechanics*
(2nd ed., §10.4, pp. 267–268, (10.59)–(10.61); Theorem 10.10, p. 268, (10.64) and
(10.66))][teschl2014quantum]. -/
noncomputable def laguerreFactor (n ℓ : ℕ) (_h : ℓ ≤ n) : ℝ[X] :=
  PhyslibAlpha.laguerre (n - ℓ) (2 * ℓ + 1)

/-- With the zero-based level index `n` and unscaled variable of `laguerreFactor`, the
constant coefficient for natural numbers `ℓ ≤ n` is `choose (s + k) s`, where `s = n - ℓ`
and `k = 2 * ℓ + 1`.

Source: Derived here from the normalization in [G. Teschl, *Mathematical Methods in Quantum
Mechanics* (2nd ed., §10.4, p. 268, (10.61) and Theorem 10.10, (10.64) and
(10.66))][teschl2014quantum]. -/
@[simp] lemma laguerreFactor_coeff_zero (n ℓ : ℕ) (h : ℓ ≤ n) :
    (laguerreFactor n ℓ h).coeff 0 = ((n - ℓ + (2 * ℓ + 1)).choose (n - ℓ) : ℝ) := by
  rw [coeff_zero_eq_eval_zero]
  exact PhyslibAlpha.eval_laguerre_zero

end RadialCoulomb
