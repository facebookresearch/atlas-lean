/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Analytic.RationalPoleDecomposition
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Tests for `WantedExt.Combinatorics.rational_pole_decomposition`. -/

open Polynomial WantedExt.Combinatorics

-- Simple and double poles with nonzero polynomial part:
-- F(z) = z^3 / ((1 - z) * (1 - 2*z)^2), roots A = {1, 1/2} with multiplicities 1 and 2.
example :
    let N : ℂ[X] := X ^ 3
    let D : ℂ[X] := (1 - X) * (1 - C 2 * X) ^ 2
    let F : ℂ → ℂ := fun z ↦ N.eval z / D.eval z
    let A := D.roots.toFinset
    let m := fun α : ℂ ↦ D.rootMultiplicity α
    A = ({1, (1 / 2 : ℂ)} : Finset ℂ) ∧
    m 1 = 1 ∧ m (1 / 2) = 2 ∧
    (∀ α ∈ A, meromorphicOrderAt F α = (-(m α : ℤ) : ℤ)) ∧
    AnalyticAt ℂ F 0 ∧
    ∃ (Q : ℂ[X]) (c : ℂ → ℕ → ℂ),
      c 1 1 ≠ 0 ∧ c (1 / 2) 2 ≠ 0 ∧
      F 0 = Q.eval 0 + c 1 1 + c (1 / 2) 1 + c (1 / 2) 2 := by
  intro N D F A m
  have hD0 : D.eval 0 ≠ 0 := by simp [D]
  have hDne : D ≠ 0 := fun h ↦ hD0 (by simp [h])
  have hcop : IsCoprime N D := by
    refine IsCoprime.pow_left ?_
    refine IsCoprime.mul_right ?_ (IsCoprime.pow_right ?_)
    · exact ⟨1, 1, by simp⟩
    · exact ⟨C 2, 1, by simp⟩
  obtain ⟨hAn, hPoles, _, Q, c, hlead, hform, _⟩ := rational_pole_decomposition N D hcop hD0
  have hA_eq : A = ({1, (1 / 2 : ℂ)} : Finset ℂ) := by
    ext α
    simp only [A, Multiset.mem_toFinset, Polynomial.mem_roots hDne, Polynomial.IsRoot, D,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_one,
      Polynomial.eval_X, Polynomial.eval_C, mul_eq_zero, sq_eq_zero_iff, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left; linear_combination -h
      · right; linear_combination -h / 2
    · rintro (rfl | rfl) <;> norm_num
  have h1mem : (1 : ℂ) ∈ A := by rw [hA_eq]; simp
  have hhalfmem : (1 / 2 : ℂ) ∈ A := by rw [hA_eq]; simp
  have hD_fact : D = C (-4 : ℂ) * ((X - C 1) ^ 1 * (X - C (1 / 2 : ℂ)) ^ 2) := by
    have h1 : (1 - X : ℂ[X]) = C (-1 : ℂ) * (X - C 1) := by simp
    have h2 : (1 - C 2 * X : ℂ[X]) = C (-2 : ℂ) * (X - C (1 / 2 : ℂ)) := by
      rw [mul_sub, ← map_mul]
      norm_num
      ring
    have hc : C (-1 : ℂ) * C (-2 : ℂ) ^ 2 = C (-4 : ℂ) := by
      rw [← map_pow, ← map_mul]
      norm_num
    rw [show D = (1 - X) * (1 - C 2 * X) ^ 2 from rfl, h1, h2, pow_one, mul_pow]
    calc C (-1 : ℂ) * (X - C 1) * (C (-2 : ℂ) ^ 2 * (X - C (1 / 2 : ℂ)) ^ 2)
        = (C (-1 : ℂ) * C (-2 : ℂ) ^ 2) * ((X - C 1) * (X - C (1 / 2 : ℂ)) ^ 2) := by ring
      _ = C (-4 : ℂ) * ((X - C 1) * (X - C (1 / 2 : ℂ)) ^ 2) := by rw [hc]
  have hm1 : m 1 = 1 := by
    rw [show m 1 = D.rootMultiplicity 1 from rfl, hD_fact]
    rw [Polynomial.rootMultiplicity_mul (by
      apply mul_ne_zero (C_ne_zero.mpr (by norm_num))
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
    rw [Polynomial.rootMultiplicity_C, zero_add]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
    rw [Polynomial.rootMultiplicity_X_sub_C_pow]
    have h0 : ((X - C (1 / 2 : ℂ)) ^ 2).rootMultiplicity 1 = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)
    rw [h0, add_zero]
  have hm2 : m (1 / 2) = 2 := by
    rw [show m (1 / 2) = D.rootMultiplicity (1 / 2) from rfl, hD_fact]
    rw [Polynomial.rootMultiplicity_mul (by
      apply mul_ne_zero (C_ne_zero.mpr (by norm_num))
      exact mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
    rw [Polynomial.rootMultiplicity_C, zero_add]
    rw [Polynomial.rootMultiplicity_mul (mul_ne_zero
      (pow_ne_zero _ (X_sub_C_ne_zero _)) (pow_ne_zero _ (X_sub_C_ne_zero _)))]
    have h0 : ((X - C (1 : ℂ)) ^ 1).rootMultiplicity (1 / 2) = 0 :=
      Polynomial.rootMultiplicity_eq_zero (by simp; norm_num)
    rw [h0, zero_add, Polynomial.rootMultiplicity_X_sub_C_pow]
  have h0notA : (0 : ℂ) ∉ A := by rw [hA_eq]; norm_num
  refine ⟨hA_eq, hm1, hm2, fun α hα ↦ (hPoles α hα).2.2.2, hAn 0 h0notA, Q, c, ?_, ?_, ?_⟩
  · have h := hlead 1 h1mem; dsimp only at h; rwa [show D.rootMultiplicity 1 = 1 from hm1] at h
  · have h := hlead (1 / 2) hhalfmem
    dsimp only at h
    rwa [show D.rootMultiplicity (1 / 2) = 2 from hm2] at h
  · have h := hform 0 h0notA
    change F 0 = Q.eval 0 +
      ∑ α ∈ A, ∑ j ∈ Finset.Icc 1 (m α), c α j * (1 - 0 / α) ^ (-(j : ℤ)) at h
    rw [hA_eq, Finset.sum_pair (by norm_num : (1 : ℂ) ≠ 1 / 2), hm1, hm2] at h
    simpa [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, add_assoc] using h

-- Constant denominator edge case: D = C 3, A = ∅, F agrees with Q everywhere.
example :
    let N : ℂ[X] := X ^ 2 + 1
    let D : ℂ[X] := C 3
    let F : ℂ → ℂ := fun z ↦ N.eval z / D.eval z
    D.roots.toFinset = ∅ ∧
    ∃ Q : ℂ[X], ∀ z : ℂ, F z = Q.eval z := by
  intro N D F
  have hD0 : D.eval 0 ≠ 0 := by simp [D]
  have hcop : IsCoprime N D := ⟨0, C (3⁻¹ : ℂ), by simp [D, ← map_mul]⟩
  obtain ⟨_, _, hEmpty, Q, _, _, _, hEq⟩ := rational_pole_decomposition N D hcop hD0
  have hA : D.roots.toFinset = ∅ := hEmpty.mpr ⟨3, by norm_num, rfl⟩
  exact ⟨hA, Q, hEq hA⟩

-- Sharpness of hD (D(0) ≠ 0): when D = X, 0 is a root in A and the conclusion α ≠ 0 fails.
example : ¬(∀ α ∈ (X : ℂ[X]).roots.toFinset, α ≠ 0) := by
  intro h
  exact h 0 (by simp) rfl

-- Sharpness of IsCoprime: when N = D = X - 1, F(1) has a removable singularity (order 0 ≠ -1).
example :
    let N : ℂ[X] := X - 1
    let D : ℂ[X] := X - 1
    let F : ℂ → ℂ := fun z ↦ N.eval z / D.eval z
    meromorphicOrderAt F 1 ≠ (-(D.rootMultiplicity 1 : ℤ) : ℤ) := by
  intro N D F
  have hEq : F =ᶠ[nhdsWithin 1 {1}ᶜ] fun _ : ℂ ↦ (1 : ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with z hz
    have : z - 1 ≠ 0 := sub_ne_zero.mpr hz
    simp [F, N, D, div_self this]
  have hMer : MeromorphicAt F 1 := (MeromorphicAt.const (1 : ℂ) 1).congr hEq.symm
  have hOrd : meromorphicOrderAt F 1 = (0 : ℤ) :=
    (meromorphicOrderAt_eq_int_iff hMer).mpr ⟨fun _ ↦ 1, analyticAt_const, one_ne_zero, by
      filter_upwards [hEq] with z hz; simpa using hz⟩
  have hm : D.rootMultiplicity 1 = 1 := by
    simpa [D] using (Polynomial.rootMultiplicity_X_sub_C (x := (1 : ℂ)) (y := (1 : ℂ)))
  rw [hOrd, hm]
  norm_num
