/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Data.Nat.Choose.Cast
import MathlibExt.Combinatorics.Enumerative.ProperHypergeometricTerm

/-! # Tests for proper hypergeometric terms -/

open Polynomial MetaMathlibExt

open scoped Nat Polynomial.Bivariate

/-! ### Factorials with an offset -/

example : offsetFactorial (2 : ℚ) 3 = 120 := by
  have h := offsetFactorial_intCast (K := ℚ) 2 3
  norm_num [Nat.factorial] at h
  exact h

-- The factorial at a negative integer is `0` by convention, and so is its inverse.
example : (offsetFactorial (2 : ℚ) (-3))⁻¹ = 0 := by
  have h := offsetFactorial_intCast (K := ℚ) 2 (-3)
  norm_num at h
  simp [h]

-- At a constant term that is not an integer the value is the Gamma ratio, for shifts of either
-- sign.
example {c : ℂ} (hc : ∀ z : ℤ, c ≠ z) (m : ℤ) :
    offsetFactorial c m = Complex.Gamma (c + m + 1) / Complex.Gamma (c + 1) := by
  have hz (z : ℤ) (i : ℕ) : c + z ≠ -i := fun h ↦
    hc (-i - z) (by push_cast; linear_combination h)
  have h1 : ¬ ∃ j : ℕ, c + m = j := fun ⟨j, hj⟩ ↦
    hc (j - m) (by push_cast; linear_combination hj)
  have h2 : ¬ ∃ j : ℕ, c + m = -(j + 1) := fun ⟨j, hj⟩ ↦
    hc (-(j + 1) - m) (by push_cast; linear_combination hj)
  rw [offsetFactorial, dite_eq_right h1, ite_eq_right h2]
  rcases le_total 0 m with hm | hm
  · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    have h3 := Complex.Gamma_add_nat_div_Gamma_eq (n := i) (c + 1) (by simpa using hz 1)
    simp [← h3, add_right_comm c]
  · obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hm)
    have h3 := Complex.Gamma_add_nat_div_Gamma_eq (n := i) (c + m + 1)
      (by simpa [add_assoc] using hz (m + 1))
    have h4 : c + m + 1 + i = c + 1 := by
      have : (m : ℂ) = -(i : ℂ) := by exact_mod_cast (neg_eq_iff_eq_neg.mp hi)
      rw [this]
      ring
    rw [h4] at h3
    rw [hi, Int.toNat_natCast, ← h3, Int.toNat_of_nonpos hm, ascPochhammer_zero, eval_one,
      one_div_div]

/-! ### Binomial coefficients -/

/-- The expression `n! / (k! (n - k)!)`. -/
private noncomputable def binomialForm : ProperHypergeometricForm ℚ where
  poly := 1
  numerator := [⟨1, 0, 0⟩]
  denominator := [⟨0, 1, 0⟩, ⟨1, -1, 0⟩]
  base := 1

private theorem isProper_choose : IsProperHypergeometricTerm
    (fun x : (Set.univ : Set (ℕ × ℤ)) ↦
      if 0 ≤ x.val.2 then (x.val.1.choose x.val.2.toNat : ℚ) else 0) := by
  have h0 (m : ℤ) : offsetFactorial (0 : ℚ) m = if 0 ≤ m then (m.toNat ! : ℚ) else 0 := by
    simpa using offsetFactorial_intCast (K := ℚ) 0 m
  refine ⟨binomialForm, fun ⟨⟨n, k⟩, _⟩ ↦ ⟨?_, ?_⟩⟩
  · intro L hL j hj
    simp only [binomialForm, List.mem_singleton] at hL
    subst hL
    simp only [IntegerLinearForm.slopePart] at hj
    push_cast at hj
    linarith [Nat.cast_nonneg (α := ℚ) n, Nat.cast_nonneg (α := ℚ) j]
  · simp only [ProperHypergeometricForm.eval, binomialForm, IntegerLinearForm.slopePart,
      List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, h0]
    by_cases hk : 0 ≤ k
    · obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
      by_cases hi : i ≤ n
      · have h1 : ((n : ℤ) - i).toNat = n - i := by omega
        simp [hi, h1, Nat.cast_choose ℚ hi, ← sub_eq_add_neg]
      · have h1 : ¬ (i : ℤ) ≤ n := by omega
        simp [h1, Nat.choose_eq_zero_of_lt (not_le.mp hi), ← sub_eq_add_neg]
    · simp [hk]

example : IsBivariateHypergeometricTerm
    (fun x : (Set.univ : Set (ℕ × ℤ)) ↦
      if 0 ≤ x.val.2 then (x.val.1.choose x.val.2.toNat : ℚ) else 0) :=
  isProper_choose.isBivariateHypergeometricTerm

/-! ### Edge cases -/

-- A numerator with a factorial at a negative integer is nowhere well-defined, so it represents
-- no function on a nonempty set.
example (P : ℚ[X][Y]) (ξ : ℚˣ) (n : ℕ) (k : ℤ) :
    ¬ (⟨P, [⟨0, 0, -1⟩], [], ξ⟩ : ProperHypergeometricForm ℚ).WellDefinedAt n k := by
  intro h
  refine h _ (List.mem_singleton_self _) 0 ?_
  simp [IntegerLinearForm.slopePart]

-- Exponential factors with negative exponents are allowed.
example : IsProperHypergeometricTerm
    (fun x : (Set.univ : Set (ℕ × ℤ)) ↦ (2 : ℚ) ^ x.val.2) :=
  ⟨⟨1, [], [], Units.mk0 2 two_ne_zero⟩, fun x ↦
    ⟨by simp [ProperHypergeometricForm.WellDefinedAt], by simp [ProperHypergeometricForm.eval]⟩⟩

-- `1 / (k + 1) = k! / (k + 1)!` for `k ≥ 0`, where the numerator is well-defined.
example : IsProperHypergeometricTerm
    (fun x : {x : ℕ × ℤ | 0 ≤ x.2} ↦ ((x.val.2 : ℚ) + 1)⁻¹) := by
  refine ⟨⟨1, [⟨0, 1, 0⟩], [⟨0, 1, 1⟩], 1⟩, fun ⟨⟨n, k⟩, hk⟩ ↦ ?_⟩
  obtain ⟨i, rfl⟩ := Int.eq_ofNat_of_zero_le hk
  have h0 : offsetFactorial (0 : ℚ) i = i ! := offsetFactorial_of_eq_natCast (by simp)
  have h1 : offsetFactorial (1 : ℚ) i = (i + 1)! :=
    offsetFactorial_of_eq_natCast (by push_cast; ring)
  constructor
  · intro L hL j hj
    rw [List.mem_singleton] at hL
    subst hL
    simp only [IntegerLinearForm.slopePart] at hj
    push_cast at hj
    linarith [Nat.cast_nonneg (α := ℚ) i, Nat.cast_nonneg (α := ℚ) j]
  · have h2 : (i ! : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
    simp [ProperHypergeometricForm.eval, IntegerLinearForm.slopePart, h0, h1, Nat.factorial_succ]
    field_simp

example : ¬ IsProperHypergeometricTerm
    (fun x : (Set.univ : Set (ℕ × ℤ)) ↦ ((x.val.1 : ℂ) ^ 2 + (x.val.2 : ℂ) ^ 2 + 1)⁻¹) :=
  isBivariateHypergeometricTerm_and_not_isProper_inv_sq_add_sq_add_one.2
