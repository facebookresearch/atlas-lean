/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Kloosterman.InverseWeight
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# The two nonconstant coefficients of the inverse phase L-function

Fix an injective complex additive character of a prime field and nonzero coefficients
`a` and `b` in that field. The sum of the weights of monic linear polynomials gives
the prime Kloosterman sum. In degree two the sum over the linear coefficient vanishes
unless the constant term is `-b/a`. In higher degrees, translating the next-to-leading
coefficient preserves the constant and linear coefficients and forces cancellation.
-/

namespace MetaMathlibExt.Kloosterman

open Finset Polynomial

/-- The complete Kloosterman sum over the units of a commutative ring with finite
unit group, for a complex additive character and two ring coefficients.
This extends `MathlibExt.NumberTheory.primeKloosterman` to composite moduli and
uses the inverse in the unit group. -/
@[expose] public noncomputable def complete {R : Type*} [CommRing R] [Fintype Rˣ]
    (ψ : AddChar R ℂ) (a b : R) : ℂ :=
  ∑ u : Rˣ, ψ (a * u + b * ↑u⁻¹)

variable {p : ℕ} [Fact p.Prime] (ψ : AddChar (ZMod p) ℂ) (a b : ZMod p)

private theorem weight_sum_one (s : Finset (ZMod p)[X])
    (hs : ∀ P, P ∈ s ↔ P.Monic ∧ P.natDegree = 1) :
    ∑ P ∈ s, weight ψ a b P = complete ψ a b := by
  have he : ∑ x : ZMod p, weight ψ a b (X - C x) = ∑ P ∈ s, weight ψ a b P := by
    refine sum_bij (fun x _ ↦ X - C x) (fun x _ ↦ (hs _).mpr
      ⟨monic_X_sub_C x, natDegree_X_sub_C x⟩) ?_ ?_ (fun _ _ ↦ rfl)
    · intro x _ y _ h
      exact C_injective (sub_right_inj.mp h)
    · intro P hP
      obtain ⟨hm, hd⟩ := (hs P).mp hP
      exact ⟨-P.coeff 0, mem_univ _, by rw [map_neg, sub_neg_eq_add, ← hm.eq_X_add_C hd]⟩
  rw [← he, ← add_sum_erase _ _ (mem_univ 0)]
  have hz : weight ψ a b (X - C 0) = 0 := by simp [weight]
  rw [hz, zero_add]
  simp only [complete, ← ZMod.inv_coe_unit]
  symm
  refine sum_bij (fun x _ ↦ (x : ZMod p)) (fun x _ ↦ mem_erase.mpr ⟨x.ne_zero, mem_univ _⟩)
    (fun _ _ _ _ h ↦ Units.ext h) ?_ ?_
  · intro x hx
    exact ⟨Units.mk0 x (mem_erase.mp hx).1, mem_univ _, rfl⟩
  intro x _
  rw [weight, nextCoeff_X_sub_C]
  simp only [coeff_sub, coeff_X, coeff_C, one_ne_zero, ite_false, ite_true, sub_zero,
    zero_sub, neg_eq_zero, x.ne_zero, one_div, inv_neg, mul_neg, neg_mul, neg_neg, sub_neg_eq_add]

private theorem weight_sum_two (hψ : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∑ v : Fin 2 → ZMod p,
      (if v 0 = 0 then 0 else ψ (-a * v (Fin.last 1) - b * (v 1 / v 0))) = p := by
  have hp : ψ.IsPrimitive := AddChar.IsPrimitive.of_ne_one (by
    intro h
    exact one_ne_zero (hψ (show ψ 1 = ψ 0 by rw [h]; rfl)))
  rw [← Equiv.sum_comp (finTwoArrowEquiv (ZMod p)).symm, Fintype.sum_prod_type]
  change ∑ c : ZMod p, ∑ r : ZMod p, (if c = 0 then 0 else ψ (-a * r - b * (r / c))) = p
  have hsum (c : ZMod p) (hc : c ≠ 0) :
      ∑ r : ZMod p, (if c = 0 then 0 else ψ (-a * r - b * (r / c))) =
        if c = -b / a then (p : ℂ) else 0 := by
    have he (r : ZMod p) : -a * r - b * (r / c) = r * (-a - b / c) := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      ring
    have hz : -a - b / c = 0 ↔ c = -b / a := by
      rw [sub_eq_zero, eq_div_iff hc, eq_div_iff ha]
      constructor <;> intro h <;> linear_combination -h
    simp only [ite_eq_right hc, he]
    rw [AddChar.sum_mulShift _ hp, ZMod.card]
    simp only [hz]
    split <;> simp
  have hc : -b / a ≠ 0 := div_ne_zero (neg_ne_zero.mpr hb) ha
  rw [sum_eq_single (-b / a)]
  · rw [hsum _ hc, ite_eq_left rfl]
  · intro c _ h
    by_cases h₀ : c = 0
    · simp [h₀]
    rw [hsum _ h₀, ite_eq_right h]
  · simp

private theorem weight_sum_gt_two (hψ : Function.Injective ψ) (ha : a ≠ 0) (n : ℕ) :
    ∑ v : Fin (n + 3) → ZMod p,
      (if v 0 = 0 then 0 else ψ (-a * v (Fin.last _) - b * (v 1 / v 0))) = 0 := by
  let i := Fin.last (n + 2)
  let g : Fin (n + 3) → ZMod p := Pi.single i 1
  let f (v : Fin (n + 3) → ZMod p) : ℂ :=
    if v 0 = 0 then 0 else ψ (-a * v i - b * (v 1 / v 0))
  have he (v : Fin (n + 3) → ZMod p) : f (v + g) = ψ (-a) * f v := by
    have h₀ : (0 : Fin (n + 3)) ≠ i := by simp [i]
    have h₁ : (1 : Fin (n + 3)) ≠ i := by
      intro h
      have := congrArg Fin.val h
      simp [i] at this
    simp only [f, g, Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne h₀,
      Pi.single_eq_of_ne h₁, add_zero]
    split
    · exact (mul_zero _).symm
    rw [← AddChar.map_add_eq_mul]
    congr 1
    ring
  have hs := Equiv.sum_comp (Equiv.addRight g) f
  change ∑ v, f (v + g) = ∑ v, f v at hs
  simp_rw [he] at hs
  rw [← Finset.mul_sum] at hs
  have hne : ψ (-a) ≠ 1 := by
    rw [← ψ.map_zero_eq_one]
    exact hψ.ne (neg_ne_zero.mpr ha)
  exact (mul_eq_zero.mp (show (ψ (-a) - 1) * ∑ v, f v = 0 by
    rw [sub_mul, hs, one_mul, sub_self])).resolve_left (sub_ne_zero.mpr hne)

/-- For prime `p`, an injective complex additive character of `ZMod p`, nonzero
`a, b` and a finset consisting of exactly the monic polynomials of degree `d`,
the sum of their weights is 1 in degree zero, the prime Kloosterman sum
in degree one, `p` in degree two, and zero in all higher degrees. -/
public theorem weight_values (hψ : Function.Injective ψ) (ha : a ≠ 0) (hb : b ≠ 0)
    (d : ℕ) (s : Finset (ZMod p)[X]) (hs : ∀ P, P ∈ s ↔ P.Monic ∧ P.natDegree = d) :
    ∑ P ∈ s, weight ψ a b P =
      if d = 0 then 1 else if d = 1 then complete ψ a b else if d = 2 then p else 0 := by
  match d with
  | 0 =>
    have h : s = {1} := by
      ext P
      rw [hs, mem_singleton]
      exact ⟨fun ⟨hm, hd⟩ ↦ hm.natDegree_eq_zero.mp hd, by rintro rfl; simp⟩
    simp [h, weight_one]
  | 1 => exact weight_sum_one ψ a b s hs
  | n + 2 =>
    let e : ↥s ≃ (Fin (n + 2) → ZMod p) :=
      ((Equiv.subtypeEquivRight hs).trans (monicEquivDegreeLT _)).trans (degreeLTEquiv _ _).toEquiv
    have he (P : ↥s) (i : Fin (n + 2)) : P.val.coeff i.val = e P i := by
      symm
      apply eraseLead_coeff_of_ne (f := P.val)
      rw [((hs _).mp P.property).2]
      exact i.isLt.ne
    rw [← sum_coe_sort]
    trans ∑ v : Fin (n + 2) → ZMod p,
      (if v 0 = 0 then 0 else ψ (-a * v (Fin.last _) - b * (v 1 / v 0)))
    · refine Fintype.sum_equiv e _ _ fun P ↦ ?_
      have hd := ((hs _).mp P.property).2
      rw [weight, nextCoeff_of_natDegree_pos (by omega), hd, ← he, ← he, ← he]
      rfl
    · cases n with
      | zero => exact weight_sum_two ψ a b hψ ha hb
      | succ n => simpa using weight_sum_gt_two ψ a b hψ ha n

end MetaMathlibExt.Kloosterman
