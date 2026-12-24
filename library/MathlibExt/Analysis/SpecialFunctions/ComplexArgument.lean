/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Arguments of a complex number

A real number `t` is an argument of a complex number `z` when `z = ‖z‖ * exp (t * I)`. Every real
number is an argument of `0`; a nonzero `z` has the arguments `arg z + 2 π k`, `k ∈ ℤ`.

## Main definitions

* `MathlibExt.Analysis.SpecialFunctions.IsArgument`: `t` is an argument of `z`.

## Basic properties

* `isArgument_zero`: every real number is an argument of `0`.
* `isArgument_arg`: Mathlib's principal argument `Complex.arg z` is an argument of `z`.
* `isArgument_iff_exists_int`: for `z ≠ 0`, the arguments of `z` are the numbers
  `Complex.arg z + 2 π k` with `k ∈ ℤ`.

## References

* The repository page
  [Argument of a complex number](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md),
  which credits Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course
  in Complex Analysis*, edition 1.6 (August 2025) (§1.2, Definition 1.2.2 and the paragraph
  following it, p. 5; exponential notation before Figure 1.2.6, p. 7; polar form following
  Example 1.2.9, p. 8; identification with the complex exponential in §3.4, Definition 3.4.1,
  p. 47) (not read; unverified)
-/

public section

open Complex Real

namespace MathlibExt.Analysis.SpecialFunctions

/-- **Argument of a complex number.** A real number $t$ is an argument of $z \in \mathbb C$ if
$z = |z| \exp(it)$. For $z = 0$ this definition admits every $t \in \mathbb R$.

Source: as defined on the repository page
[Argument of a complex number](https://github.com/facebookresearch/atlas-lean/blob/e3648d35d4c993659114d5283ebf8d0992403219/graph/roadmap/Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/argument-of-a-complex-number.md),
which credits Matthias Beck, Gerald Marchesi, Dennis Pixton and Lucas Sabalka, *A First Course in
Complex Analysis*, edition 1.6 (August 2025) (§1.2, Definition 1.2.2 and the paragraph following
it, p. 5; exponential notation before Figure 1.2.6, p. 7; polar form following Example 1.2.9,
p. 8; identification with the complex exponential in §3.4, Definition 3.4.1, p. 47)
(not read; unverified). -/
def IsArgument (z : ℂ) (t : ℝ) : Prop :=
  z = ‖z‖ * exp (t * I)

-- Every real number is an argument of `0`.
theorem isArgument_zero (t : ℝ) : IsArgument 0 t := by
  simp [IsArgument]

-- Mathlib's principal argument `Complex.arg z` is an argument of `z`: Mathlib's
-- `Complex.norm_mul_exp_arg_mul_I` stated with `IsArgument`.
theorem isArgument_arg (z : ℂ) : IsArgument z (arg z) :=
  (norm_mul_exp_arg_mul_I z).symm

-- For `z ≠ 0`, the arguments of `z` are the numbers `arg z + 2 π k` with `k ∈ ℤ`: Mathlib's
-- `Complex.exp_eq_exp_iff_exists_int` applied to `Complex.norm_mul_exp_arg_mul_I`.
theorem isArgument_iff_exists_int {z : ℂ} (hz : z ≠ 0) {t : ℝ} :
    IsArgument z t ↔ ∃ k : ℤ, t = arg z + 2 * π * k := by
  have hn : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
  constructor
  · intro h
    have he : exp (t * I) = exp (arg z * I) := by
      apply mul_left_cancel₀ hn
      rw [← h, norm_mul_exp_arg_mul_I]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp he
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    linarith
  · rintro ⟨k, rfl⟩
    unfold IsArgument
    have he : exp (↑(arg z + 2 * π * k) * I) = exp (arg z * I) :=
      exp_eq_exp_iff_exists_int.mpr ⟨k, by push_cast; ring⟩
    rw [he, norm_mul_exp_arg_mul_I]

end MathlibExt.Analysis.SpecialFunctions
