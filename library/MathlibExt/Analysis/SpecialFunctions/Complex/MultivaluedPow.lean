/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# The values of a multivalued complex power

For `a ≠ 0` and `b` in `ℂ`, the multivalued power `P(a, b)` is the set of the numbers
`exp (b L)` over all logarithms `L` of `a`, that is over all `L` with `exp L = a`, not only the
principal one. Writing `a = r e^{iθ}` with `r > 0` and `-π < θ ≤ π`, these logarithms are
`L = ln r + i (θ + 2πn)` for `n ∈ ℤ`.

## Main definitions

* `Complex.multivaluedPow a b`: the set `{exp (b L) : exp L = a}`.

## Main results

* `Complex.setOf_exp_eq`: for `a ≠ 0`, the logarithms of `a` are `ln ‖a‖ + i (arg a + 2πn)`,
  `n ∈ ℤ`.
* `Complex.multivaluedPow_eq_range`: for `a ≠ 0`, the multivalued power is the set of the values
  `exp (b (ln ‖a‖ + i (arg a + 2πn)))`, `n ∈ ℤ`.

## References

* [J. C. Ponce Campuzano, *Complex Analysis* (chapters 2 and 3) (not read;
  unverified)][poncecampuzano2019complex]
-/

open Real

@[expose] public section

namespace Complex

/-- **The multivalued complex power.** For $a, b \in \mathbb{C}$, the multivalued power with base
$a$ and exponent $b$ is the set
$$P(a, b) = \{\exp(bL) : L \in \mathbb{C},\ \exp L = a\},$$
taken over all logarithms $L$ of $a$, not only the principal one. For $a \ne 0$ this is exactly
the multivalued power of a nonzero base. The same formula is used for every $a$: at $a = 0$ there
is no $L$ with $\exp L = 0$, so the set is empty.

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 3, The Complex Power Function, the
opening definition of the generalized power and the display of the integer-indexed logarithms)
(not read; unverified)][poncecampuzano2019complex]. -/
noncomputable def multivaluedPow (a b : ℂ) : Set ℂ :=
  (fun L => exp (b * L)) '' {L | exp L = a}

/-- **The logarithms of a nonzero complex number.** Let $a \ne 0$ and write $a = r e^{i\theta}$
with $r = |a| > 0$ and $-\pi < \theta \le \pi$, so that $\theta = \arg a$. The solutions $L$ of
$\exp L = a$ are exactly
$$L = \ln r + i(\theta + 2\pi n), \qquad n \in \mathbb{Z}.$$

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 2, The Logarithmic Function, first
subsection, the solution of the complex exponential equation in polar coordinates) (not read;
unverified)][poncecampuzano2019complex]. The proof is derived here. -/
theorem setOf_exp_eq {a : ℂ} (ha : a ≠ 0) :
    {L : ℂ | exp L = a} =
      Set.range fun n : ℤ => (Real.log ‖a‖ : ℂ) + (arg a + 2 * π * n) * I := by
  have hlog : log a = (Real.log ‖a‖ : ℂ) + arg a * I := by
    apply ext <;> simp [log_re, log_im]
  ext L
  simp only [Set.mem_ofPred_eq, Set.mem_range]
  rw [show exp L = a ↔ exp L = exp (log a) by rw [exp_log ha], exp_eq_exp_iff_exists_int, hlog]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [hn]; ring⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by rw [← hn]; ring⟩

/-- **The values of a multivalued complex power.** Let $a \ne 0$ and $b$ be complex numbers, and
write $a = r e^{i\theta}$ with $r = |a| > 0$ and $-\pi < \theta \le \pi$. Then the multivalued
power $P(a, b) = \{\exp(bL) : \exp L = a\}$ is the set of the numbers
$$\exp\bigl(b(\ln r + i(\theta + 2\pi n))\bigr), \qquad n \in \mathbb{Z}.$$

Source: [J. C. Ponce Campuzano, *Complex Analysis* (chapter 3, The Complex Power Function, the
opening definition of the generalized power and the display of the integer-indexed logarithms)
(not read; unverified)][poncecampuzano2019complex]. The proof is derived here. -/
theorem multivaluedPow_eq_range {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    multivaluedPow a b =
      Set.range fun n : ℤ => exp (b * ((Real.log ‖a‖ : ℂ) + (arg a + 2 * π * n) * I)) := by
  rw [multivaluedPow, setOf_exp_eq ha, ← Set.range_comp]
  rfl

end Complex
