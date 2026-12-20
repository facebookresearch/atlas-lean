/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FiniteMultipleZetaLevelTwoMulColoredFiniteMZVTwelve

/-!
# Tests for level-12 colored finite zeta values

Both level-12 identities are specialized to the odd weight 3, and their sum to weight 5.
Concrete components at
the primes 13 and 17 check both colors with nonzero sums and nonzero Bernoulli factors.

Source: Shin-ichiro Seki, *Regular Primes, Non-Wieferich Primes, and Finite
Multiple Zeta Values of Level N*, INTEGERS 24 (2024), Article A22 (arXiv:2310.06809).
-/

namespace MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelTwoMulColoredFiniteMZVTwelve

open Filter MetaMathlibExt

example : ∀ᶠ p in atTop, p.Prime →
    let Z : ZMod p := ((bernoulli' (p - 3)).num : ZMod p) *
      ((bernoulli' (p - 3)).den : ZMod p)⁻¹ * (3 : ZMod p)⁻¹
    2 * coloredFiniteMZV p 12 ![3] ![-(2 : ZMod 12) * p] =
      (((2 : ZMod p) ^ 3)⁻¹ - ((3 : ZMod p) ^ 3)⁻¹ - ((4 : ZMod p) ^ 3)⁻¹ +
        ((12 : ZMod p) ^ 3)⁻¹) * Z := by
  filter_upwards [two_mul_coloredFiniteMZV_twelve (k := 3) (by decide) (by decide)] with p hp hprime
  exact (hp hprime).1

example : ∀ᶠ p in atTop, p.Prime →
    let Z : ZMod p := ((bernoulli' (p - 3)).num : ZMod p) *
      ((bernoulli' (p - 3)).den : ZMod p)⁻¹ * (3 : ZMod p)⁻¹
    2 * coloredFiniteMZV p 12 ![3] ![-(3 : ZMod 12) * p] =
      (((3 : ZMod p) ^ 3)⁻¹ - ((4 : ZMod p) ^ 3)⁻¹ - ((6 : ZMod p) ^ 3)⁻¹ +
        ((12 : ZMod p) ^ 3)⁻¹) * Z := by
  filter_upwards [two_mul_coloredFiniteMZV_twelve (k := 3) (by decide) (by decide)] with p hp hprime
  exact (hp hprime).2

example : ∀ᶠ p in atTop, p.Prime →
    let Z : ZMod p := ((bernoulli' (p - 5)).num : ZMod p) *
      ((bernoulli' (p - 5)).den : ZMod p)⁻¹ * (5 : ZMod p)⁻¹
    2 * (coloredFiniteMZV p 12 ![5] ![-(2 : ZMod 12) * p] +
      coloredFiniteMZV p 12 ![5] ![-(3 : ZMod 12) * p]) =
        (((2 : ZMod p) ^ 5)⁻¹ - 2 * ((4 : ZMod p) ^ 5)⁻¹ -
          ((6 : ZMod p) ^ 5)⁻¹ + 2 * ((12 : ZMod p) ^ 5)⁻¹) * Z := by
  filter_upwards [two_mul_coloredFiniteMZV_twelve (k := 5) (by decide) (by decide)] with p hp hprime
  obtain ⟨h2, h3⟩ := hp hprime
  dsimp only at h2 h3 ⊢
  linear_combination h2 + h3


example : coloredFiniteMZV 13 12 ![3] ![-(2 : ZMod 12) * 13] = 12 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  decide +kernel

example : coloredFiniteMZV 13 12 ![3] ![-(3 : ZMod 12) * 13] = 1 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  decide +kernel

example : coloredFiniteMZV 17 12 ![3] ![-(2 : ZMod 12) * 17] = 3 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  decide +kernel

example : coloredFiniteMZV 17 12 ![3] ![-(3 : ZMod 12) * 17] = 8 := by
  rw [← finiteMZVColored_some, finiteMZVColored_eq_sum_ite]
  decide +kernel

example :
    let Z : ZMod 13 := ((bernoulli' (13 - 3)).num : ZMod 13) *
      ((bernoulli' (13 - 3)).den : ZMod 13)⁻¹ * (3 : ZMod 13)⁻¹
    Z ≠ 0 ∧
      (((2 : ZMod 13) ^ 3)⁻¹ - ((3 : ZMod 13) ^ 3)⁻¹ - ((4 : ZMod 13) ^ 3)⁻¹ +
        ((12 : ZMod 13) ^ 3)⁻¹) * Z = 11 ∧
      (((3 : ZMod 13) ^ 3)⁻¹ - ((4 : ZMod 13) ^ 3)⁻¹ - ((6 : ZMod 13) ^ 3)⁻¹ +
        ((12 : ZMod 13) ^ 3)⁻¹) * Z = 2 := by
  decide +kernel

example :
    let Z : ZMod 17 := ((bernoulli' (17 - 3)).num : ZMod 17) *
      ((bernoulli' (17 - 3)).den : ZMod 17)⁻¹ * (3 : ZMod 17)⁻¹
    Z ≠ 0 ∧
      (((2 : ZMod 17) ^ 3)⁻¹ - ((3 : ZMod 17) ^ 3)⁻¹ - ((4 : ZMod 17) ^ 3)⁻¹ +
        ((12 : ZMod 17) ^ 3)⁻¹) * Z = 6 ∧
      (((3 : ZMod 17) ^ 3)⁻¹ - ((4 : ZMod 17) ^ 3)⁻¹ - ((6 : ZMod 17) ^ 3)⁻¹ +
        ((12 : ZMod 17) ^ 3)⁻¹) * Z = 16 := by
  decide +kernel

end MathlibExtTest.NumberTheory.FiniteMultipleZetaLevelTwoMulColoredFiniteMZVTwelve
