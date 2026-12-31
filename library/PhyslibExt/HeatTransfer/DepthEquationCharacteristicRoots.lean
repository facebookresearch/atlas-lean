/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic

/-!
# Characteristic roots of the heat depth equation

Factor the heat equation’s characteristic polynomial to identify its two distinct complex roots.

## i. Overview

For a sinusoidal thermal forcing, the depth equation has two complex characteristic roots.
Writing `2 * k * β ^ 2 = ω` lets us factor its characteristic polynomial without choosing a
branch of the complex square root.

## ii. Key results

- `HeatConduction.depth_equation_characteristic_roots` identifies the two distinct
  roots of the characteristic polynomial.

## iii. Table of contents

- A. Factorization and distinct roots

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
  (§5.3.2, pp. 290–291)][lebl2026diffyqs612].
-/

namespace HeatConduction

/-! ## A. Factorization and distinct roots -/

/-- **Characteristic roots of the heat depth equation.** The claim attributed to Lebl is that
for positive reals $k, \omega, \beta$ with $2k\beta^2 = \omega$, the complex polynomial
$kr^2-i\omega$ has exactly the two distinct zeros $-(1+i)\beta$ and $(1+i)\beta$, where $i$ is
the imaginary unit. Positivity of $\omega$ follows from the other hypotheses.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers*
(§5.3.2, p. 291)][lebl2026diffyqs] (not read; unverified). -/
public theorem depth_equation_characteristic_roots {k ω β : ℝ}
    (hk : 0 < k) (_hω : 0 < ω) (hβ : 0 < β) (hscale : 2 * k * β ^ 2 = ω) :
    let a : ℂ := (1 + Complex.I) * (β : ℂ)
    a ≠ -a ∧ ∀ r : ℂ, (k : ℂ) * r ^ 2 - Complex.I * (ω : ℂ) = 0 ↔ r = -a ∨ r = a := by
  intro a
  have ha : 0 < a.re := by simpa [a] using hβ
  refine ⟨fun h => (neg_lt_self ha).ne' (congrArg Complex.re h), fun r => ?_⟩
  have ha2 : a ^ 2 = 2 * Complex.I * (β : ℂ) ^ 2 := by
    dsimp only [a]
    rw [mul_pow, add_sq, Complex.I_sq]
    ring
  have factor : (k : ℂ) * r ^ 2 - Complex.I * (ω : ℂ) =
      (k : ℂ) * ((r + a) * (r - a)) := by
    rw [← sq_sub_sq, ha2, ← hscale]
    push_cast
    ring
  rw [factor, mul_eq_zero_iff_left (Complex.ofReal_ne_zero.mpr hk.ne'), mul_eq_zero,
    add_eq_zero_iff_eq_neg, sub_eq_zero]

end HeatConduction
