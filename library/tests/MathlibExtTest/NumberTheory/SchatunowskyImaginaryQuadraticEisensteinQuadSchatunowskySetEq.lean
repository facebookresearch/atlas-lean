/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SchatunowskyImaginaryQuadraticEisensteinQuadSchatunowskySetEq
import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic

/-! # Tests for the first three Schatunowsky sets of the Eisenstein integers -/

namespace MathlibExtTest.NumberTheory.SchatunowskyImaginaryQuadraticEisensteinQuadSchatunowskySetEq

open NumberField MetaMathlibExt

/-- The third cyclotomic field has discriminant `-3`. -/
theorem discr_cyclotomicField_three : discr (CyclotomicField 3 ℚ) = -3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [IsCyclotomicExtension.Rat.discr_prime 3 (CyclotomicField 3 ℚ)]
  norm_num

/-- Rational integers `n` have norm `n ^ 2` in the Eisenstein integers. -/
theorem absNorm_natCast_three (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 (CyclotomicField 3 ℚ))}) = n ^ 2 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
    CyclotomicField.isCyclotomicExtension 3 ℚ
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    IsCyclotomicExtension.Rat.finrank 3 (CyclotomicField 3 ℚ), Nat.totient_prime Nat.prime_three]

-- First set: `3` has norm `9`, so it lies in `Q_1`.
example : (3 : 𝓞 (CyclotomicField 3 ℚ)) ∈ quadSchatunowskySet (CyclotomicField 3 ℚ) 1 := by
  have h := absNorm_natCast_three 3
  simp only [Nat.cast_ofNat] at h
  rw [(eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).1]
  exact Or.inl ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

-- First set: products `γ π` with `N(γ) = 4` lie in `Q_1`.
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (γ π : 𝓞 K)
    (hπ : Ideal.absNorm (Ideal.span {π}) = 3) (hγ : Ideal.absNorm (Ideal.span {γ}) = 4) :
    γ * π ∈ quadSchatunowskySet K 1 := by
  rw [(eisenstein_quadSchatunowskySet_eq hK).1]
  exact Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩)

-- First set: products `2 γ π` with `N(γ) = 3` lie in `Q_1`.
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (γ π : 𝓞 K)
    (hπ : Ideal.absNorm (Ideal.span {π}) = 3) (hγ : Ideal.absNorm (Ideal.span {γ}) = 3) :
    γ * (2 * π) ∈ quadSchatunowskySet K 1 := by
  rw [(eisenstein_quadSchatunowskySet_eq hK).1]
  exact Or.inr (Or.inr ⟨γ, π, hπ, by omega, by omega, rfl⟩)

-- Second set: `5` has norm `25`, so it lies in `Q_2`.
example : (5 : 𝓞 (CyclotomicField 3 ℚ)) ∈ quadSchatunowskySet (CyclotomicField 3 ℚ) 2 := by
  have h := absNorm_natCast_three 5
  simp only [Nat.cast_ofNat] at h
  rw [(eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).2.1]
  exact Or.inl ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

-- Second set: products `γ π`, `2 γ π` and `14 γ π` in the stated norm ranges lie in `Q_2`.
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (γ π : 𝓞 K)
    (hπ : Ideal.absNorm (Ideal.span {π}) = 3) (hγ : Ideal.absNorm (Ideal.span {γ}) = 3) :
    γ * (14 * π) ∈ quadSchatunowskySet K 2 := by
  rw [(eisenstein_quadSchatunowskySet_eq hK).2.1]
  exact Or.inr (Or.inr (Or.inr ⟨γ, π, hπ, by omega, by omega, rfl⟩))

example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (γ π : 𝓞 K)
    (hπ : Ideal.absNorm (Ideal.span {π}) = 3) (hγ : Ideal.absNorm (Ideal.span {γ}) = 13) :
    γ * π ∈ quadSchatunowskySet K 2 ∧ γ * (2 * π) ∈ quadSchatunowskySet K 2 := by
  rw [(eisenstein_quadSchatunowskySet_eq hK).2.1]
  exact ⟨Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩))⟩

-- Third set: `9` has norm `81`, so it lies in `Q_3`.
example : (9 : 𝓞 (CyclotomicField 3 ℚ)) ∈ quadSchatunowskySet (CyclotomicField 3 ℚ) 3 := by
  have h := absNorm_natCast_three 9
  simp only [Nat.cast_ofNat] at h
  rw [(eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).2.2.1]
  exact Or.inl ⟨by rw [h]; norm_num, by rw [h]; norm_num⟩

-- Third set: the products in the stated norm ranges, and the associates of `182 π`, lie in `Q_3`.
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (γ π : 𝓞 K)
    (hπ : Ideal.absNorm (Ideal.span {π}) = 3) (hγ : Ideal.absNorm (Ideal.span {γ}) = 31) :
    γ * π ∈ quadSchatunowskySet K 3 ∧ γ * (2 * π) ∈ quadSchatunowskySet K 3 ∧
      γ * (14 * π) ∈ quadSchatunowskySet K 3 ∧ 182 * π ∈ quadSchatunowskySet K 3 := by
  rw [(eisenstein_quadSchatunowskySet_eq hK).2.2.1]
  exact ⟨Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩),
    Or.inr (Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩)),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨γ, π, hπ, by omega, by omega, rfl⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨π, hπ, Associated.refl _⟩)))⟩

-- Largest element of `Q_1`: every element has norm at most `48`, so `7` (norm `49`) is not in
-- `Q_1`.
example : (7 : 𝓞 (CyclotomicField 3 ℚ)) ∉ quadSchatunowskySet (CyclotomicField 3 ℚ) 1 := by
  intro h7
  obtain ⟨π, hπ, -, hmax⟩ := (eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).2.2.2.1
  have h := absNorm_natCast_three 7
  have h4 := absNorm_natCast_three 4
  simp only [Nat.cast_ofNat] at h h4
  have := (hmax 7 h7).1
  rw [h, ← Ideal.span_singleton_mul_span_singleton, map_mul, h4, hπ] at this
  norm_num at this

-- Largest element of `Q_2`: `42 ∈ Q_2`, and `43` (norm `1849 > 1764`) is not in `Q_2`.
example : (42 : 𝓞 (CyclotomicField 3 ℚ)) ∈ quadSchatunowskySet (CyclotomicField 3 ℚ) 2 ∧
    (43 : 𝓞 (CyclotomicField 3 ℚ)) ∉ quadSchatunowskySet (CyclotomicField 3 ℚ) 2 := by
  obtain ⟨h42, hmax⟩ := (eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).2.2.2.2.1
  refine ⟨h42, fun h43 => ?_⟩
  have h := absNorm_natCast_three 43
  have h' := absNorm_natCast_three 42
  simp only [Nat.cast_ofNat] at h h'
  have := (hmax 43 h43).1
  rw [h, h'] at this
  norm_num at this

-- Largest element of `Q_3`: `182 π` lies in `Q_3`, and `316` (norm `99856 > 99372`) does not.
example : (316 : 𝓞 (CyclotomicField 3 ℚ)) ∉ quadSchatunowskySet (CyclotomicField 3 ℚ) 3 := by
  intro h316
  obtain ⟨π, hπ, -, hmax⟩ :=
    (eisenstein_quadSchatunowskySet_eq discr_cyclotomicField_three).2.2.2.2.2
  have h := absNorm_natCast_three 316
  have h182 := absNorm_natCast_three 182
  simp only [Nat.cast_ofNat] at h h182
  have := (hmax 316 h316).1
  rw [h, ← Ideal.span_singleton_mul_span_singleton, map_mul, h182, hπ] at this
  norm_num at this

-- Uniqueness of the largest element of `Q_2` up to units.
example {K : Type*} [Field K] [NumberField K] (hK : discr K = -3) (α : 𝓞 K)
    (hα : α ∈ quadSchatunowskySet K 2)
    (hN : Ideal.absNorm (Ideal.span {α}) = Ideal.absNorm (Ideal.span {(42 : 𝓞 K)})) :
    Associated α 42 :=
  ((eisenstein_quadSchatunowskySet_eq hK).2.2.2.2.1.2 α hα).2 hN

end MathlibExtTest.NumberTheory.SchatunowskyImaginaryQuadraticEisensteinQuadSchatunowskySetEq
