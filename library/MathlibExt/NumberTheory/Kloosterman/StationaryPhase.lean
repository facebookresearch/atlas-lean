/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.WeightValues
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Tactic.LinearCombination

/-!
# Stationary phase for the inverse on finite rings

For a primitive complex additive character of a finite commutative ring, averaging
translations by multiples of `h` with `h² = 0` restricts the sum to the stationary
units. If `u³ = 0`, `h * u = 0`, and twice the inverse coefficient is a unit,
averaging translations by multiples of `u` gives a quadratic sum bound there.
-/

namespace MetaMathlibExt.Kloosterman

open Finset
open scoped ComplexConjugate

variable {R : Type*} [CommRing R] [Fintype R] [DecidableEq R]

private theorem norm_quadratic_sq (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b : R) :
    ‖∑ t : R, ψ (a * t + b * t ^ 2)‖ ^ 2 ≤
      (Fintype.card R : ℝ) * #{t : R | 2 * b * t = 0} := by
  let f (t : R) := a * t + b * t ^ 2
  have he : (∑ t, ψ (f t)) * conj (∑ t, ψ (f t)) =
      ∑ h : R, ψ (f h) * ∑ t : R, ψ (t * (2 * b * h)) := by
    rw [map_sum, mul_sum]
    simp_rw [mul_sum]
    rw [sum_comm (s := univ) (t := univ) (f := fun h t ↦ ψ (f h) * ψ (t * (2 * b * h)))]
    refine sum_congr rfl fun t _ ↦ ?_
    rw [sum_mul, ← Equiv.sum_comp (Equiv.addLeft t) (fun x ↦ ψ (f x) * conj (ψ (f t)))]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    change f (t + h) + -f t = _
    unfold f
    ring
  change ‖∑ t, ψ (f t)‖ ^ 2 ≤ _
  rw [sq]
  have hn := congrArg (fun z : ℂ ↦ ‖z‖) he
  rw [norm_mul, Complex.norm_conj] at hn
  rw [hn]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul, AddChar.norm_apply, one_mul, AddChar.sum_mulShift _ hψ,
    Complex.norm_natCast, Nat.cast_ite, Nat.cast_zero, apply_ite norm, norm_zero]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

/-- For coefficients in a finite commutative ring and a multiplier `h`, the units
where `h` annihilates the numerator of the derivative of the inverse phase. -/
@[expose] public def stationary (a b h : R) : Finset Rˣ :=
  univ.filter fun x ↦ h * (a * (x : R) ^ 2 - b) = 0

private theorem stationary_iff (a b h : R) (x : Rˣ) :
    x ∈ stationary a b h ↔ h * (a - b * (↑x⁻¹ : R) ^ 2) = 0 := by
  rw [← (x.isUnit.pow 2).mul_left_eq_zero (a := h * (a - b * (↑x⁻¹ : R) ^ 2))]
  simp only [stationary, mem_filter, mem_univ, true_and, mul_assoc, sub_mul, ← mul_pow,
    Units.inv_mul, one_pow, mul_one]

private theorem shifted_sum (ψ : AddChar R ℂ) (a b h t : R) (ht : t ^ 3 = 0) (hh : h * t = 0) :
    ∑ x ∈ stationary a b h, ψ (a * x + b * ↑x⁻¹) =
      ∑ x ∈ stationary a b h, ψ (a * x + b * ↑x⁻¹) *
        ψ ((a - b * (↑x⁻¹ : R) ^ 2) * t + b * (↑x⁻¹ : R) ^ 3 * t ^ 2) := by
  let g (x : Rˣ) := (↑x⁻¹ : R) - (↑x⁻¹ : R) ^ 2 * t + (↑x⁻¹ : R) ^ 3 * t ^ 2
  have hi (x : Rˣ) : ((x : R) + t) * g x = 1 := by
    unfold g
    linear_combination (1 - (↑x⁻¹ : R) * t + (↑x⁻¹ : R) ^ 2 * t ^ 2) * x.mul_inv +
      (↑x⁻¹ : R) ^ 3 * ht
  let e (x : Rˣ) : Rˣ := ⟨x + t, g x, hi x, (mul_comm _ _).trans (hi x)⟩
  have inj : Function.Injective e := fun x y hxy ↦
    Units.ext (add_right_cancel (show (x : R) + t = ↑y + t from congrArg Units.val hxy))
  symm
  refine sum_equiv (Equiv.ofBijective e (Finite.injective_iff_bijective.mp inj)) ?_ ?_
  · intro x
    simp only [stationary, mem_filter, mem_univ, true_and]
    change _ ↔ h * (a * ((x : R) + t) ^ 2 - b) = 0
    rw [show h * (a * ((x : R) + t) ^ 2 - b) = h * (a * (x : R) ^ 2 - b) by
      linear_combination a * (2 * (x : R) + t) * hh]
  · intro x _
    rw [← AddChar.map_add_eq_mul]
    congr 1
    change _ = a * ((x : R) + t) + b * g x
    unfold g
    ring

private theorem stationary_average (ψ : AddChar R ℂ) (a b h u : R)
    (hu : u ^ 3 = 0) (hh : h * u = 0) :
    (Fintype.card R : ℂ) * ∑ x ∈ stationary a b h, ψ (a * x + b * ↑x⁻¹) =
      ∑ x ∈ stationary a b h, ψ (a * x + b * ↑x⁻¹) * ∑ t : R,
        ψ ((a - b * (↑x⁻¹ : R) ^ 2) * u * t + b * (↑x⁻¹ : R) ^ 3 * u ^ 2 * t ^ 2) := by
  simp_rw [mul_sum (s := univ)]
  rw [sum_comm (s := stationary a b h), ← nsmul_eq_mul, ← card_univ, ← sum_const]
  refine sum_congr rfl fun t _ ↦ ?_
  rw [shifted_sum ψ a b h (u * t) (by rw [mul_pow, hu, zero_mul]) (by
    rw [← mul_assoc, hh, zero_mul])]
  simp only [mul_pow, mul_assoc]

private theorem complete_stationary (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b h : R)
    (hh : h ^ 2 = 0) :
    complete ψ a b = ∑ x ∈ stationary a b h, ψ (a * x + b * ↑x⁻¹) := by
  apply mul_left_cancel₀ (show (Fintype.card R : ℂ) ≠ 0 by exact_mod_cast Fintype.card_ne_zero)
  have he := stationary_average ψ a b 0 h (by rw [pow_succ, hh, zero_mul]) (zero_mul _)
  have hzero : stationary a b 0 = univ := by simp [stationary]
  rw [hzero] at he
  rw [complete, he, mul_sum]
  conv_rhs => rw [show stationary a b h =
    univ.filter (fun x : Rˣ ↦ h * (a - b * (↑x⁻¹ : R) ^ 2) = 0) by
      ext x
      simp only [stationary_iff, mem_filter, mem_univ, true_and], sum_filter]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [hh, mul_zero, zero_mul, add_zero, mul_comm _ h, mul_comm (h * _) _,
    AddChar.sum_mulShift _ hψ]
  split <;> simp [mul_comm]

/-- A primitive additive character on a finite commutative ring gives a complete sum
bounded by the number of stationary units for any square-zero multiplier. -/
public theorem norm_complete_stationary (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b h : R)
    (hh : h ^ 2 = 0) : ‖complete ψ a b‖ ≤ (stationary a b h).card := by
  rw [complete_stationary ψ hψ a b h hh]
  exact (norm_sum_le _ _).trans (by simp [AddChar.norm_apply])

/-- For a primitive additive character on a finite commutative ring, suppose `h² = u³ = hu = 0`
and twice the inverse coefficient is a unit. Averaging the complete sum over shifts by `u`
gains the square root of the index of the kernel of multiplication by `u²`. -/
public theorem stationary_quadratic (ψ : AddChar R ℂ) (hψ : ψ.IsPrimitive) (a b h u : R)
    (hh : h ^ 2 = 0) (hu : u ^ 3 = 0) (hhu : h * u = 0) (hb : IsUnit (2 * b)) :
    (Fintype.card R : ℝ) * ‖complete ψ a b‖ ≤
      (stationary a b h).card * Real.sqrt (Fintype.card R * #{t : R | u ^ 2 * t = 0}) := by
  rw [complete_stationary ψ hψ a b h hh, ← Complex.norm_natCast, ← norm_mul,
    stationary_average ψ a b h u hu hhu]
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x _ ↦ ?_
  rw [norm_mul, AddChar.norm_apply, one_mul, Real.le_sqrt (norm_nonneg _) (by positivity)]
  refine (norm_quadratic_sq ψ hψ _ _).trans ?_
  have hx := hb.mul ((x⁻¹).isUnit.pow 3)
  have he (t : R) : 2 * (b * (↑x⁻¹ : R) ^ 3 * u ^ 2) * t = 0 ↔ u ^ 2 * t = 0 := by
    rw [← hx.mul_right_eq_zero (b := u ^ 2 * t)]
    simp only [mul_assoc]
  simp only [he, Complex.norm_natCast, le_refl]

end MetaMathlibExt.Kloosterman
