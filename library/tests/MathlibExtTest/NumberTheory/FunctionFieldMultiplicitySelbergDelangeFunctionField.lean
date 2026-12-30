/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FunctionFieldMultiplicitySelbergDelangeFunctionField

/-!
# Tests for the Selberg–Delange theorem for function fields

Specialize to a coefficient supported in degree one and check the resulting bounds
at a positive integer and at a zero of the reciprocal Gamma function.
-/

namespace MathlibExtTest.NumberTheory.FunctionFieldMultiplicitySelbergDelangeFunctionField

open Polynomial

private noncomputable def coefficient (_ : ℂ) (a : ℕ) : ℂ :=
  if a = 1 then 2 else 0

private noncomputable def convolution (z : ℂ) (n : ℕ) : ℂ :=
  ∑ a ∈ Finset.range (n + 1),
    coefficient z a * (2 : ℂ) ^ (n - a) * (ascPochhammer ℂ (n - a)).eval z /
      ((n - a).factorial : ℂ)

example : ∃ K : ℝ, 1 ≤ K ∧ ∀ n : ℕ, 1 ≤ n →
    ‖convolution 3 n - (2 : ℂ) ^ n * (n : ℂ) ^ (2 : ℕ) / 2‖ ≤ K * 2 ^ n * n := by
  let w (a : ℕ) : ℝ := ‖coefficient 0 a‖ * ((a : ℝ) + 1) ^ (2 * 4 + 2 : ℝ) / 2 ^ a
  have hw : Summable w := by
    refine (hasSum_ite_eq (1 : ℕ) (w 1)).summable.congr fun a => ?_
    by_cases ha : a = 1
    · simp [ha]
    · simp [w, coefficient, ha]
  have hB : ∃ M : ℝ, ∀ z : ℂ, ‖z‖ ≤ 4 →
      Summable (fun a : ℕ => ‖coefficient z a‖ * ((a : ℝ) + 1) ^ (2 * 4 + 2 : ℝ) / 2 ^ a) ∧
        ∑' a : ℕ, ‖coefficient z a‖ * ((a : ℝ) + 1) ^ (2 * 4 + 2 : ℝ) / 2 ^ a ≤ M :=
    ⟨∑' a, w a, fun _ _ => ⟨hw, le_rfl⟩⟩
  obtain ⟨K, hK⟩ := MetaMathlibExt.selbergDelange_functionField
    2 (by norm_num) 4 (by norm_num) coefficient convolution (fun _ _ => rfl) hB
  have hmass (z : ℂ) : ∑' a : ℕ, coefficient z a / (2 : ℂ) ^ a = 1 := by
    refine ((hasSum_ite_eq (1 : ℕ) (1 : ℂ)).congr_fun fun a => ?_).tsum_eq
    by_cases ha : a = 1
    · norm_num [ha, coefficient]
    · simp [coefficient, ha]
  have hzero := hK 0 (by simp) 1 le_rfl
  have hK₁ : 1 ≤ K := by
    norm_num [convolution, coefficient, Finset.sum_range_succ, Complex.Gamma_zero] at hzero
    linarith
  refine ⟨K, hK₁, fun n hn => ?_⟩
  have h := hK (3 : ℂ) (by norm_num) n hn
  have hGamma : Complex.Gamma (3 : ℂ) = 2 := by
    simp [Nat.factorial]
  have hpow : (3 : ℂ) - 1 = ((2 : ℕ) : ℂ) := by norm_num
  push_cast at h
  rw [hmass, mul_one, hGamma, hpow, Complex.cpow_natCast] at h
  have hre : (3 : ℂ).re - 2 = 1 := by norm_num
  rw [hre, Real.rpow_one] at h
  exact h

end MathlibExtTest.NumberTheory.FunctionFieldMultiplicitySelbergDelangeFunctionField
