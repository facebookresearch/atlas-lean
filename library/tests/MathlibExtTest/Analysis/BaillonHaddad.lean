/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.BaillonHaddad
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Tactic.NormNum

/-!
# Tests for Baillon–Haddad

`MathlibExtTest.Analysis.BaillonHaddad.quadratic_cycle` exercises both directions of each
equivalence on `x ↦ x ^ 2` with the sharp constant `L = 2`.
`MathlibExtTest.Analysis.BaillonHaddad.quadratic_upper_requires_two` derives the necessary
smoothness constant from a quadratic upper bound, using distinct points.
`MathlibExtTest.Analysis.BaillonHaddad.quadratic_gradient` supplies the concrete gradient.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.BaillonHaddad

private theorem quadratic_gradient (x : ℝ) : gradient (fun t : ℝ => t ^ 2) x = 2 * x := by
  simpa using (hasDerivAt_pow 2 x).hasGradientAt'.gradient

/-- `MathlibExtTest.Analysis.BaillonHaddad.quadratic_cycle` computes all four bounds for the
square function after traversing all six directions of the equivalences. -/
public theorem quadratic_cycle :
    (∀ x y : ℝ, ‖2 * x - 2 * y‖ ≤ 2 * ‖x - y‖) ∧
    (∀ x y : ℝ, y ^ 2 ≤ x ^ 2 + 2 * x * (y - x) + ‖y - x‖ ^ 2) ∧
    (∀ x y : ℝ, x ^ 2 + 2 * x * (y - x) + 1 / 4 * ‖2 * y - 2 * x‖ ^ 2 ≤ y ^ 2) ∧
    (∀ x y : ℝ, 1 / 2 * ‖2 * x - 2 * y‖ ^ 2 ≤ (2 * x - 2 * y) * (x - y)) := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  have hdiff : Differentiable ℝ (fun x : ℝ => x ^ 2) := fun x =>
    (hasDerivAt_pow 2 x).differentiableAt
  have heq := WantedExt.Analysis.BaillonHaddadWanted.baillon_haddad hconv hdiff
    (L := 2) (by norm_num)
  have hA : ∀ x y : ℝ, ‖gradient (fun t : ℝ => t ^ 2) x -
      gradient (fun t : ℝ => t ^ 2) y‖ ≤ 2 * ‖x - y‖ := by
    intro x y
    rw [quadratic_gradient, quadratic_gradient, ← mul_sub, norm_mul]
    norm_num
  have hB := heq.1.mp hA
  have hC := heq.2.1.mp hB
  have hD := heq.2.2.mp hC
  have hC' := heq.2.2.mpr hD
  have hB' := heq.2.1.mpr hC'
  have hA' := heq.1.mpr hB'
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [quadratic_gradient] using hA'
  · simpa [quadratic_gradient, mul_comm] using hB'
  · intro x y
    convert hC' x y using 1; norm_num [quadratic_gradient, mul_comm]
  · simpa [quadratic_gradient, mul_comm] using hD

/-- `MathlibExtTest.Analysis.BaillonHaddad.quadratic_upper_requires_two` shows that any positive
constant in the square function's quadratic upper bound is at least two. -/
public theorem quadratic_upper_requires_two {L : ℝ} (hL : 0 < L)
    (hupper : ∀ x y : ℝ, y ^ 2 ≤ x ^ 2 + 2 * x * (y - x) + L / 2 * ‖y - x‖ ^ 2) :
    2 ≤ L := by
  have hconv : ConvexOn ℝ Set.univ (fun x : ℝ => x ^ 2) := even_two.convexOn_pow
  have hdiff : Differentiable ℝ (fun x : ℝ => x ^ 2) := fun x =>
    (hasDerivAt_pow 2 x).differentiableAt
  have heq := WantedExt.Analysis.BaillonHaddadWanted.baillon_haddad hconv hdiff hL
  have hB : ∀ x y : ℝ, y ^ 2 ≤ x ^ 2 +
      inner ℝ (gradient (fun t : ℝ => t ^ 2) x) (y - x) + L / 2 * ‖y - x‖ ^ 2 := by
    simpa [quadratic_gradient, mul_comm] using hupper
  have hA := heq.1.mpr hB
  simpa [quadratic_gradient] using hA 0 1

end MathlibExtTest.Analysis.BaillonHaddad
