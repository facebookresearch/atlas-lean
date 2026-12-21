/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Data.EReal.Operations

/-!
# Convex subdifferential

A subgradient is a continuous linear functional that gives an affine lower bound through a
finite point of an extended-real-valued function.

## References

* R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, §23.
* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., Springer, 2017, Chapter 16 (subdifferentials on Hilbert spaces).
-/

namespace MetaMathlibExt

/-- **Convex subdifferential.** For an extended-real-valued function $f$ on a real normed space
and a point $x$ where $f(x)$ is finite, the subdifferential consists of the continuous real linear
functionals $g$ satisfying $f(x) + g(y-x) \le f(y)$ for every $y$. The set is empty when $f(x)$
is either infinity. The definition does not require convexity of $f$. -/
public def convexSubdifferential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {g | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (g (y - x) : EReal) ≤ f y}

/-- **Membership in the convex subdifferential.** A continuous real linear functional $g$
belongs to the subdifferential of $f$ at $x$ if and only if $f(x)$ is neither $-\infty$ nor
$+\infty$ and $f(x) + g(y-x) \le f(y)$ for every $y$. Here $g(y-x)$ is viewed as an extended
real number in the inequality. -/
public theorem mem_convexSubdifferential_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} {x : E} {g : E →L[ℝ] ℝ} :
    g ∈ convexSubdifferential f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ y, f x + (g (y - x) : EReal) ≤ f y :=
  Iff.rfl

end MetaMathlibExt
