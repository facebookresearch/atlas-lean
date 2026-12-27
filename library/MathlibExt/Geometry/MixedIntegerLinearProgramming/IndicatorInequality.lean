/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul

/-!
# A valid big-M bound for an indicator inequality

For a set $X \subseteq \mathbb{R}^n$ and a constant $M$ that bounds $a^{\mathsf T} x - b$ on $X$,
the statement below says that, at points of $X$ and for $z \in \{0, 1\}$, the implication
$z = 1 \implies a^{\mathsf T} x \le b$ is the single linear row $a^{\mathsf T} x \le b + M (1 - z)$.
It belongs with the mixed-integer linear models of
`MathlibExt.Geometry.MixedIntegerLinearProgram`, but its statement uses only a dot product.

## References

* [MOSEK, *Modeling Cookbook*, version 3.4.0][mosek-cookbook-v3-4-0] (not read; unverified)
* [J. Linderoth, *Computational Integer Programming*][linderoth2007computational]
  (not read; unverified)
-/

@[expose] public section

namespace MathlibExt.Geometry.MixedIntegerLinearProgram

/-- **A valid big-M bound for an indicator inequality.** Let $n$ be a natural number, let $X$ be a
subset of $\mathbb{R}^n$, let $a = (a_1, \dots, a_n)$ be a vector of $\mathbb{R}^n$, and let $b$
and $M$ be real numbers such that $a^{\mathsf T} y - b \le M$ for every $y \in X$, where
$a^{\mathsf T} y = \sum_{i=1}^{n} a_i y_i$ for $y = (y_1, \dots, y_n)$. Let $x \in X$, and let
$z$ be a real number with $z \in \{0, 1\}$. Then the implication
$z = 1 \implies a^{\mathsf T} x \le b$ holds if and only if $a^{\mathsf T} x \le b + M (1 - z)$.

Source: [MOSEK, *Modeling Cookbook*, version 3.4.0 (chapter 9, §9.1.3, indicator
constraints)][mosek-cookbook-v3-4-0] (not read; unverified); [J. Linderoth, *Computational Integer
Programming* (slide 22)][linderoth2007computational] (not read; unverified), where the indicator
variable is written $\delta$ and $M$ is an upper bound on $a^{\mathsf T} x - b$. -/
public theorem indicator_iff_bigM_row {n : ℕ} {X : Set (Fin n → ℝ)} {a : Fin n → ℝ}
    {b M : ℝ} (hM : ∀ y ∈ X, a ⬝ᵥ y - b ≤ M) {x : Fin n → ℝ} (hx : x ∈ X)
    {z : ℝ} (hz : z ∈ ({0, 1} : Set ℝ)) :
    (z = 1 → a ⬝ᵥ x ≤ b) ↔ a ⬝ᵥ x ≤ b + M * (1 - z) := by
  rcases hz with rfl | rfl
  · simp only [zero_ne_one, IsEmpty.forall_iff, true_iff, sub_zero, mul_one]
    exact sub_le_iff_le_add'.mp (hM x hx)
  · simp

end MathlibExt.Geometry.MixedIntegerLinearProgram
