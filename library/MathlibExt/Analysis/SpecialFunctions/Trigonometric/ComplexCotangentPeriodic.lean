/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Periodicity of the complex cotangent

On the domain of the complex cotangent, $\pi$ is a period: if $z \in \mathbb{C}$ and
$\sin z \neq 0$, then $\cot(z + \pi)$ is defined and equals $\cot z$.

## Main statements

* `MathlibExt.Complex.cot_add_pi_of_sin_ne_zero`: for $\sin z \neq 0$, both $\sin(z + \pi) \neq 0$
  and $\cot(z + \pi) = \cot z$.

## Implementation notes

The cotangent is Mathlib's `Complex.cot`, defined at every $w \in \mathbb{C}$ by
$\cot w = \cos w / \sin w$, which is $0$ where $\sin w = 0$ (division by zero gives zero). Its
domain in the usual sense is the set where $\sin w \neq 0$, so "$\cot(z + \pi)$ is defined" is
stated as $\sin(z + \pi) \neq 0$.

## References

* [R. Gardner, *Complex Variables* (§3.34, Note 3.34.B, p. 2, and p. 5)][gardner2024complex]
  (not read; unverified)
-/

@[expose] public section

open Real

namespace MathlibExt.Complex

/-- **Periodicity of the complex cotangent.** Let $z$ be a complex number with $\sin z \neq 0$.
Then $\sin(z + \pi) \neq 0$, so the cotangent is defined at $z + \pi$, and
$\cot(z + \pi) = \cot z$. Here $\cot w = \cos w / \sin w$, taken to be $0$ where $\sin w = 0$, so
being defined at $w$ means $\sin w \neq 0$.

Source: [R. Gardner, *Complex Variables* (§3.34, Note 3.34.B, p. 2, and p. 5)][gardner2024complex]
(not read; unverified). The proof is derived here. It applies `Complex.sin_add_pi`,
`Complex.cos_add_pi`, `Complex.cot_eq_cos_div_sin` and `neg_div_neg_eq`, with the routine step
`neg_ne_zero`. Equivalently, its equality is Mathlib's `Function.Antiperiodic.div` applied to
`Complex.cos_antiperiodic` and `Complex.sin_antiperiodic` (with `Complex.cot_eq_cos_div_sin`), and
its first part follows from `Complex.sin_antiperiodic`. -/
theorem cot_add_pi_of_sin_ne_zero {z : ℂ} (hz : Complex.sin z ≠ 0) :
    Complex.sin (z + π) ≠ 0 ∧ Complex.cot (z + π) = Complex.cot z := by
  refine ⟨?_, ?_⟩
  · rw [Complex.sin_add_pi]
    exact neg_ne_zero.mpr hz
  · rw [Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin, Complex.sin_add_pi,
      Complex.cos_add_pi, neg_div_neg_eq]

end MathlibExt.Complex
