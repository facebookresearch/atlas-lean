/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquareSplittingConvolutionSquareSplitConvBivariateIso
import Mathlib.NumberTheory.ArithmeticFunction.Zeta
import Mathlib.Tactic.NormNum

/-!
# Tests for the square-splitting convolution in squarefree and square-root coordinates

With `ζC` the constant function `1` on positive integers, with complex values,
`(ζC ⋆ ζC)(12) = 4`: in the coordinates `12 = 3 * 2 ^ 2` the double sum runs over the two
divisors of `3` and the two divisors of `2`. At `4 = 1 * 2 ^ 2` it has two terms, while the same
double sum written with the non-squarefree first coordinate `4 = 4 * 1 ^ 2` would have three, so
the squarefree hypothesis matters. Any values can be prescribed on the numbers `u * v ^ 2`, for
example `f (u * v ^ 2) = u + v`, which gives `f 12 = 5` and `f 1 = 2`, and a function vanishing
on all of them is zero.
-/

namespace MathlibExtTest.NumberTheory.SquareSplittingConvolutionSquareSplitConvBivariateIso

open MetaMathlibExt ArithmeticFunction

/-- The constant function `1` on positive integers, with complex values. -/
local notation "ζC" => ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ)

/-- The convolution of `ζC` with itself at `12 = 3 * 2 ^ 2` has `2 * 2 = 4` terms. -/
private theorem zeta_conv_zeta_twelve :
    squareSplitConv ζC ζC 12 = 4 := by
  have h := squareSplitConv_bivariate_iso.1 ζC ζC 3 2 Nat.prime_three.squarefree (by norm_num)
  rw [show 3 * 2 ^ 2 = 12 by norm_num] at h
  rw [h, show Nat.divisors 3 = {1, 3} by decide, show Nat.divisors 2 = {1, 2} by decide]
  simp
  norm_num

/-- At `4 = 1 * 2 ^ 2` the convolution has two terms. -/
private theorem zeta_conv_zeta_four :
    squareSplitConv ζC ζC 4 = 2 := by
  have h := squareSplitConv_bivariate_iso.1 ζC ζC 1 2 squarefree_one (by norm_num)
  rw [show 1 * 2 ^ 2 = 4 by norm_num] at h
  rw [h, show Nat.divisors 1 = {1} by decide, show Nat.divisors 2 = {1, 2} by decide]
  simp
  norm_num

/-- The double sum in the non-squarefree coordinates `4 = 4 * 1 ^ 2` has three terms, not the
two of `zeta_conv_zeta_four`. -/
private theorem nonsquarefree_coords_sum :
    (∑ u₁ ∈ Nat.divisors 4, ∑ v₁ ∈ Nat.divisors 1,
      ζC (u₁ * v₁ ^ 2) * ζC ((4 / u₁) * (1 / v₁) ^ 2)) = 3 := by
  rw [show Nat.divisors 4 = {1, 2, 4} by decide, show Nat.divisors 1 = {1} by decide]
  simp
  norm_num

/-- Prescribing `u + v` on the numbers `u * v ^ 2` gives `f 12 = 5` and `f 1 = 2`. -/
private theorem prescribed_values :
    ∃ f : ArithmeticFunction ℂ, f 12 = 5 ∧ f 1 = 2 := by
  obtain ⟨f, hf, -⟩ := squareSplitConv_bivariate_iso.2 fun u v => (u : ℂ) + v
  refine ⟨f, ?_, ?_⟩
  · have h := hf 3 2 Nat.prime_three.squarefree (by norm_num)
    rw [show 3 * 2 ^ 2 = 12 by norm_num] at h
    rw [h]
    norm_num
  · have h := hf 1 1 squarefree_one one_pos
    rw [show 1 * 1 ^ 2 = 1 by norm_num] at h
    rw [h]
    norm_num

/-- A function vanishing on every `u * v ^ 2` with `u` squarefree and `v ≥ 1` is zero. -/
private theorem eq_zero_of_vanishing (f : ArithmeticFunction ℂ)
    (hf : ∀ u v, Squarefree u → 0 < v → f (u * v ^ 2) = 0) : f = 0 :=
  (squareSplitConv_bivariate_iso.2 fun _ _ => 0).unique hf fun _ _ _ _ => rfl

end MathlibExtTest.NumberTheory.SquareSplittingConvolutionSquareSplitConvBivariateIso
