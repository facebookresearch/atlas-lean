/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.Ring

/-!
# Characteristic roots of the heat depth equation

## i. Overview

For positive real parameters `k`, `ω`, and `β` satisfying `2 * k * β ^ 2 = ω`, the quadratic
polynomial `k * r ^ 2 - i * ω` over `ℂ` factors as `k * (r + a) * (r - a)` with
`a = (1 + i) * β`. Consequently, its zeros are exactly `-a` and `a`, and these two roots are
distinct.

The positivity hypothesis `_hω : 0 < ω` is retained for compatibility with the stated result
and is unused in the proof because it follows from `hk`, `hβ`, and `hscale`.

## ii. Key results

- `HeatConduction.depth_equation_characteristic_roots`: distinctness and exact classification
  of the complex roots of `k * r ^ 2 - i * ω = 0`.

## iii. Table of contents

- A. Characteristic roots

## iv. References

- [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2,
  p. 291)][lebl2026diffyqs] (not read; unverified)
-/

public section

namespace HeatConduction

/-! ## A. Characteristic roots -/

/-- **Characteristic roots of the heat depth equation.** For positive reals $k, \omega, \beta$
with $2k\beta^2 = \omega$, the complex polynomial $kr^2 - i\omega$ has exactly the two distinct
zeros $-(1 + i)\beta$ and $(1 + i)\beta$, where $i$ is the imaginary unit. The hypothesis
`_hω : 0 < ω` is retained from the problem statement and is unused in the proof, since positivity
of $\omega$ follows from the other hypotheses.

Source: [J. Lebl, *Notes on Diffy Qs: Differential Equations for Engineers* (§5.3.2,
p. 291)][lebl2026diffyqs] (not read; unverified). The proof is derived here. -/
theorem depth_equation_characteristic_roots {k ω β : ℝ}
    (hk : 0 < k) (_hω : 0 < ω) (hβ : 0 < β) (hscale : 2 * k * β ^ 2 = ω) :
    let a : ℂ := (1 + Complex.I) * (β : ℂ)
    a ≠ -a ∧ ∀ r : ℂ,
      (k : ℂ) * r ^ 2 - Complex.I * (ω : ℂ) = 0 ↔ r = -a ∨ r = a := by
  intro a
  refine ⟨?_, ?_⟩
  · intro h
    have hre := congrArg Complex.re h
    simp only [a, Complex.mul_re, Complex.add_re, Complex.one_re, Complex.I_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, mul_zero, sub_zero, add_zero,
      one_mul] at hre
    exact lt_asymm hβ (neg_pos.mp (hre ▸ hβ))
  · intro r
    have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
    have hfac : (k : ℂ) * r ^ 2 - Complex.I * (ω : ℂ) = (k : ℂ) * (r + a) * (r - a) := by
      have hω_eq : (ω : ℂ) = 2 * (k : ℂ) * (β : ℂ) ^ 2 := by
        exact_mod_cast hscale.symm
      rw [hω_eq]
      dsimp only [a]
      calc (k : ℂ) * r ^ 2 - Complex.I * (2 * (k : ℂ) * (β : ℂ) ^ 2)
          = (k : ℂ) * r ^ 2 -
              (k : ℂ) * (1 + 2 * Complex.I + Complex.I ^ 2) * (β : ℂ) ^ 2 := by
            rw [Complex.I_sq]; ring
        _ = (k : ℂ) * (r + (1 + Complex.I) * (β : ℂ)) *
              (r - (1 + Complex.I) * (β : ℂ)) := by
            ring
    rw [hfac, mul_assoc, mul_eq_zero, mul_eq_zero]
    simp only [hk_ne, false_or, add_eq_zero_iff_eq_neg, sub_eq_zero]

end HeatConduction
