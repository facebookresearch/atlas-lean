/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes

/-!
# Tests for the border words and codes of Lucas numbers
-/

namespace MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes

open MetaMathlibExt

-- For `n = 2`: the negative parts of the expansions of `L_4 = 7`, `L_5 = 11`, `L_5 + 1 = 12` and
-- `L_6 - 1 = 17` are `{-4}`, `{-2, -4}`, `{-6, -1, -3}` and `{-6}`, with codes `0`,
-- `F_3 - 1 = 1`, `F_6 - 1 = 7` and `0`.
example (S₁ S₂ S₃ S₄ : Finset ℤ) (h₁ : IsBasePhiExpansion 7 S₁)
    (h₂ : IsBasePhiExpansion 11 S₂) (h₃ : IsBasePhiExpansion 12 S₃)
    (h₄ : IsBasePhiExpansion 17 S₄) :
    S₁.filter (· < 0) = {-4} ∧ S₂.filter (· < 0) = {-2, -4} ∧
      S₃.filter (· < 0) = {-6, -1, -3} ∧ S₄.filter (· < 0) = {-6} ∧
      ∑ i ∈ S₁.filter (· < 0), Nat.fib (i + 4).toNat = 0 ∧
      ∑ i ∈ S₂.filter (· < 0), Nat.fib (i + 4).toNat = 1 ∧
      ∑ i ∈ S₃.filter (· < 0), Nat.fib (i + 6).toNat = 7 ∧
      ∑ i ∈ S₄.filter (· < 0), Nat.fib (i + 6).toNat = 0 := by
  obtain ⟨e₁, e₂, e₃, e₄, c₁, c₂, c₃, c₄⟩ :=
    basePhi_lucas_border_codes 2 (by norm_num) S₁ S₂ S₃ S₄ h₁ h₂ h₃ h₄
  refine ⟨by simpa using e₁, by rw [e₂]; decide, by rw [e₃]; decide, by simpa using e₄,
    by simpa using c₁, ?_, ?_, by rw [e₄]; simp⟩
  · simpa [Nat.fib] using c₂
  · simpa [Nat.fib, add_assoc] using c₃

-- For `n = 3` the code of `L_7 = 29` is `F_5 - 1 = 4`, the sum `F_4 + F_2 + F_0` over the
-- negative positions `-2, -4, -6`.
example (S₁ S₂ S₃ S₄ : Finset ℤ) (h₁ : IsBasePhiExpansion 18 S₁)
    (h₂ : IsBasePhiExpansion 29 S₂) (h₃ : IsBasePhiExpansion 30 S₃)
    (h₄ : IsBasePhiExpansion 46 S₄) :
    S₂.filter (· < 0) = {-2, -4, -6} ∧ ∑ i ∈ S₂.filter (· < 0), Nat.fib (i + 6).toNat = 4 := by
  obtain ⟨-, e₂, -, -, -, c₂, -, -⟩ :=
    basePhi_lucas_border_codes 3 (by norm_num) S₁ S₂ S₃ S₄ h₁ h₂ h₃ h₄
  exact ⟨by rw [e₂]; decide, by simpa [Nat.fib] using c₂⟩

-- Corollary: for every `n ≥ 1`, the digit at position `-1` is `0` in the expansion of
-- `L_{2n+1}` and `1` in that of `L_{2n+1} + 1`, while the lowest digit `1` of `L_{2n}` sits at
-- `-2n` and that of `L_{2n+2} - 1` at `-2n - 2`.
example (n : ℕ) (hn : 1 ≤ n) (S₁ S₂ S₃ S₄ : Finset ℤ)
    (h₁ : IsBasePhiExpansion (lucasNumber (2 * n)) S₁)
    (h₂ : IsBasePhiExpansion (lucasNumber (2 * n + 1)) S₂)
    (h₃ : IsBasePhiExpansion (lucasNumber (2 * n + 1) + 1) S₃)
    (h₄ : IsBasePhiExpansion (lucasNumber (2 * n + 2) - 1) S₄) :
    (-1 : ℤ) ∉ S₂ ∧ (-1 : ℤ) ∈ S₃ ∧ -(2 * n : ℤ) ∈ S₁ ∧ -(2 * n + 2 : ℤ) ∈ S₄ := by
  obtain ⟨e₁, e₂, e₃, e₄, -⟩ :=
    basePhi_lucas_border_codes n hn S₁ S₂ S₃ S₄ h₁ h₂ h₃ h₄
  have m₂ : (-1 : ℤ) ∉ S₂.filter (· < 0) := by
    rw [e₂]
    simp only [Finset.mem_image, Finset.mem_Icc, not_exists, not_and]
    omega
  have m₃ : (-1 : ℤ) ∈ S₃.filter (· < 0) := by
    rw [e₃]
    exact Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩, by norm_num⟩)
  have m₁ : -(2 * n : ℤ) ∈ S₁.filter (· < 0) := by
    rw [e₁]
    exact Finset.mem_singleton_self _
  have m₄ : -(2 * n + 2 : ℤ) ∈ S₄.filter (· < 0) := by
    rw [e₄]
    exact Finset.mem_singleton_self _
  exact ⟨fun h => m₂ (Finset.mem_filter.mpr ⟨h, by norm_num⟩), (Finset.mem_filter.mp m₃).1,
    (Finset.mem_filter.mp m₁).1, (Finset.mem_filter.mp m₄).1⟩

-- For `n = 2`: `L_5 = 11 = φ^4 + φ^2 + 1 + φ^(-2) + φ^(-4)`.
example : IsBasePhiExpansion 11 {-4, -2, 0, 2, 4} := by
  have h := isBasePhiExpansion_lucasNumber_two_mul_add_one 2
  rwa [show (insert 0 ((Finset.range 2).image (fun i : ℕ => 2 * (i : ℤ) + 2) ∪
      (Finset.range 2).image (fun i : ℕ => -(2 * (i : ℤ) + 2))) : Finset ℤ) =
        {-4, -2, 0, 2, 4} by decide] at h

-- For `n = 1`: `L_3 + 1 = 5 = φ^3 + φ^(-1) + φ^(-4)`.
example : IsBasePhiExpansion 5 {-4, -1, 3} := by
  have h := isBasePhiExpansion_lucasNumber_two_mul_add_one_add_one 1
  rwa [show (insert (2 * ((1 : ℕ) : ℤ) + 1) (insert (-(2 * ((1 : ℕ) : ℤ) + 2))
      ((Finset.range 1).image (fun i : ℕ => -(2 * (i : ℤ) + 1)))) : Finset ℤ) =
        {-4, -1, 3} by decide] at h

end MathlibExtTest.NumberTheory.Digits.BasePhiStructureBasePhiLucasBorderCodes
