/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Equivalent norms

Two real-valued functions on a set, typically two norms on one vector space, are equivalent when
each is bounded above by a positive multiple of the other.

## Main definitions

* `MathlibExt.Analysis.Normed.EquivalentNorms`: the two-sided bound $c\, n_1 \le n_2 \le C\, n_1$
  with constants $c, C > 0$.

## Implementation notes

The notation `‖x‖` refers to the one `Norm` instance that Lean infers for the type of `x`, so it
cannot name two norms on one type at once. The definition takes the two norms as functions to
$\mathbb{R}$, so that it applies to the norms of two normed structures on one carrier, to seminorms
and to norms given as plain functions. It asks nothing of the functions, as the bound itself needs
nothing.

## References

* [J. K. Hunter and B. Nachtergaele, *Applied Analysis*
  (Definition 5.21, §5.2, p. 101)][hunter2001applied]
-/

@[expose] public section

namespace MathlibExt.Analysis.Normed

/-- **Equivalent norms.** Let $X$ be a set and let $n_1, n_2 \colon X \to \mathbb{R}$ be two
functions, typically two norms $\|\cdot\|_1 = n_1$ and $\|\cdot\|_2 = n_2$ on a vector space $X$.
They are *equivalent* if, for some positive real numbers $c$ and $C$, every $x \in X$ satisfies
$c\, n_1(x) \le n_2(x) \le C\, n_1(x)$.

Source: introduced here, for any functions $n_1, n_2 : X \to \mathbb{R}$, as the equivalence of
norms of [J. K. Hunter and B. Nachtergaele, *Applied Analysis* (Definition 5.21, §5.2,
p. 101)][hunter2001applied], which is defined there for two norms on one linear space. -/
def EquivalentNorms {X : Type*} (n₁ n₂ : X → ℝ) : Prop :=
  ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x : X, c * n₁ x ≤ n₂ x ∧ n₂ x ≤ C * n₁ x

end MathlibExt.Analysis.Normed
