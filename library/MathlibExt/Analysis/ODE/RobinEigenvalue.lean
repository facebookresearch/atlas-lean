/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Robin eigenvalues on a centered interval

A real number `λ` is an eigenvalue of the Robin problem on `[-L, L]` with parameters `α` and `β`
when some real `C²` function `X`, not identically zero, solves `-X'' = λ X` inside the interval and
satisfies `X' (-L) = α X (-L)` and `X' L = -β X L`.

## Main definitions

* `MathlibExt.Analysis.ODE.IsRobinEigenvalue`: `λ` is an eigenvalue of the Robin problem on
  `[-L, L]` with parameters `α` and `β`.

## Implementation notes

The function `X` is a real function on `ℝ`; only its values on `[-L, L]` enter. It is `C²` on the
closed interval (`ContDiffOn ℝ 2 X (Set.Icc (-L) L)`), so that its derivatives at the endpoints are
one-sided; there they are the derivatives within `[-L, L]` (`derivWithin`). Inside the interval its
second derivative is `deriv (deriv X)`. The definition takes any real `L`; the problem is posed for
`L > 0`. An eigenfunction is even when `X (-x) = X x` and odd when `X (-x) = -X x` for every
`x ∈ Set.Icc (-L) L`; Mathlib's `Function.Even` and `Function.Odd` ask the same for every real
`x`, which is stronger for a function on `ℝ`.

## References

* [V. Ivrii, *Partial Differential Equations* (§4.2.2, Examples 4.2.6–4.2.7, pp. 135–136;
  Appendix 4.A, p. 168) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.ODE

/-- **Robin eigenfunctions on a centered interval.** Fix real numbers $L$, $\alpha$ and $\beta$.
For the interval $[-L, L]$ a real number $\lambda$ is an eigenvalue of this Robin problem if there
is a real $C^2$ function $X$ on $[-L, L]$, not identically zero there, satisfying
$$-X'' = \lambda X \quad (-L < x < L), \qquad X'(-L) = \alpha X(-L), \qquad X'(L) = -\beta X(L).$$
Primes are derivatives in the same increasing coordinate, with one-sided derivatives at the
endpoints. Equal Robin parameters mean $\alpha = \beta$, not equal signs in the two derivative
equations. An eigenfunction is even if $X(-x) = X(x)$ and odd if $X(-x) = -X(x)$. The problem is
posed for $L > 0$; the definition does not use it.

Source: [V. Ivrii, *Partial Differential Equations* (§4.2.2, Examples 4.2.6–4.2.7,
pp. 135–136; Appendix 4.A, p. 168) (not read; unverified)][ivrii2021pde]. -/
def IsRobinEigenvalue (L α β lam : ℝ) : Prop :=
  ∃ X : ℝ → ℝ, ContDiffOn ℝ 2 X (Icc (-L) L) ∧ (∃ x ∈ Icc (-L) L, X x ≠ 0) ∧
    (∀ x ∈ Ioo (-L) L, -deriv (deriv X) x = lam * X x) ∧
    derivWithin X (Icc (-L) L) (-L) = α * X (-L) ∧ derivWithin X (Icc (-L) L) L = -β * X L

end MathlibExt.Analysis.ODE
