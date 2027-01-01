/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Energy and length of a hanging chain graph

A uniform chain hangs between anchors with horizontal coordinates `0` and `b`. For a height graph
`y` on `[0, b]`, its energy is `g * ∫ x in 0..b, y x * √(1 + y' x ^ 2)` and its length is
`∫ x in 0..b, √(1 + y' x ^ 2)`. The fixed-length problem minimizes the energy among `C¹` graphs
with the prescribed anchor heights and a prescribed length.

## Main definitions

* `MathlibExt.Analysis.Variational.chainEnergy` and `MathlibExt.Analysis.Variational.chainLength`:
  the energy and the length of a graph.
* `MathlibExt.Analysis.Variational.IsFixedLengthChainMinimizer`: `y` solves the fixed-length
  problem.

## Implementation notes

A height graph is a real function `y` on `ℝ`; only its values on `[0, b]` enter. Being `C¹` on
`[0, b]` is `ContDiffOn ℝ 1 y (Set.Icc 0 b)`. In the integrals the derivative is `deriv y`; at the
endpoints `0` and `b` its value need not be the one-sided derivative, but two points do not change
an integral. The anchor heights are `A` at `0` and `B` at `b`, the gravitational acceleration is
`g` and the prescribed length is `L`. The definitions take any real `b` and `g`; the problem is
posed for `b > 0` and `g > 0`.

## References

* [V. Ivrii, *Partial Differential Equations*
  (§10.2.3, Example 10.2.2, p. 304) (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

open Set

namespace MathlibExt.Analysis.Variational

/-- **Energy and length of a hanging chain graph.** Let the fixed anchors of a uniform chain have
horizontal coordinates $0$ and $b > 0$. A $C^1$ height graph $y$ on $[0, b]$ has the prescribed
anchor heights at the endpoints. With unit mass per unit length and constant downward
gravitational acceleration of magnitude $g > 0$, the energy and the length are
$$E[y] = g \int_0^b y(x) \sqrt{1 + y'(x)^2} \, dx, \qquad
\ell[y] = \int_0^b \sqrt{1 + y'(x)^2} \, dx.$$
The fixed-length problem minimizes $E$ among admissible graphs with $\ell[y] = L$ for the
prescribed chain length $L$. This specifies the problem, not a proof that a minimizing graph
exists. This definition is the energy $E[y]$; it takes any real $b$ and $g$ and any function $y$.

Source: [V. Ivrii, *Partial Differential Equations*
(§10.2.3, Example 10.2.2, p. 304) (not read; unverified)][ivrii2021pde]. -/
noncomputable def chainEnergy (g b : ℝ) (y : ℝ → ℝ) : ℝ :=
  g * ∫ x in (0)..b, y x * Real.sqrt (1 + deriv y x ^ 2)

-- The length `ℓ[y] = ∫ x in 0..b, √(1 + y' x ^ 2)` of the height graph `y`.
@[nolint docBlame]
noncomputable def chainLength (b : ℝ) (y : ℝ → ℝ) : ℝ :=
  ∫ x in (0)..b, Real.sqrt (1 + deriv y x ^ 2)

-- `y` solves the fixed-length problem with anchor heights `A` at `0` and `B` at `b` and length `L`:
-- it is `C¹` on `[0, b]` with those heights, its length is `L`, and its energy is at most that of
-- every such graph of length `L`.
@[nolint docBlame]
def IsFixedLengthChainMinimizer (g b A B L : ℝ) (y : ℝ → ℝ) : Prop :=
  (ContDiffOn ℝ 1 y (Icc 0 b) ∧ y 0 = A ∧ y b = B) ∧ chainLength b y = L ∧
    ∀ z : ℝ → ℝ, ContDiffOn ℝ 1 z (Icc 0 b) → z 0 = A → z b = B → chainLength b z = L →
      chainEnergy g b y ≤ chainEnergy g b z

end MathlibExt.Analysis.Variational
