/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosProblem419

/-!
# Tests for factorial divisor-count ratios

The examples check both branches of the harmonic staircase and a composite factorial step.
-/

open MathlibExt.NumberTheory.ErdosProblem419Wanted

example : factorialDivisorRatio 3 = 2 := by
  have hs₁ : ArithmeticFunction.sigma 0 24 = 8 := by decide
  have hs₂ : ArithmeticFunction.sigma 0 6 = 4 := by decide
  norm_num [factorialDivisorRatio, Nat.factorial, hs₁, hs₂]

set_option maxRecDepth 2048 in
example : factorialDivisorRatio 5 = 15 / 8 := by
  have hs₁ : ArithmeticFunction.sigma 0 720 = 30 := by decide
  have hs₂ : ArithmeticFunction.sigma 0 120 = 16 := by decide
  norm_num [factorialDivisorRatio, Nat.factorial, hs₁, hs₂]

example : MapClusterPt (1 : ℝ) Filter.atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  change (1 : ℝ) ∈ {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio}
  rw [h]
  exact Or.inl rfl

example : MapClusterPt (3 / 2 : ℝ) Filter.atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  change (3 / 2 : ℝ) ∈ {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio}
  rw [h]
  exact Or.inr ⟨2, by norm_num, by norm_num⟩

example : ¬MapClusterPt (3 : ℝ) Filter.atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  change (3 : ℝ) ∉ {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio}
  rw [h]
  rintro (he | ⟨k, hk, he⟩)
  · norm_num at he
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have : (1 : ℝ) / k ≤ 1 := (div_le_one (by linarith)).mpr hk'
    linarith

example : ¬MapClusterPt (0 : ℝ) Filter.atTop factorialDivisorRatio := by
  have h : {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio} = limitPointSet :=
    conjecture_holds
  change (0 : ℝ) ∉ {x : ℝ | MapClusterPt x Filter.atTop factorialDivisorRatio}
  rw [h]
  rintro (he | ⟨k, _, he⟩)
  · norm_num at he
  · have : (0 : ℝ) ≤ 1 / (k : ℝ) := by positivity
    linarith
