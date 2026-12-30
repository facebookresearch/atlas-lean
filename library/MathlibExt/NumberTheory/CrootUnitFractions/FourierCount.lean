/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Algebra.BigOperators.Field

/-!
# Finite Fourier counting for reciprocal sums

Averaging the generating product over one period counts subsets with integral reciprocal
sum. When the denominators are positive and their total reciprocal mass is below two,
the only integral possibilities are the empty sum and a unit sum.

See [E. S. Croot III, *On a coloring conjecture about unit fractions*
(§1, (1.3))][croot2003unitfractions].
-/

open Finset

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Generating product for subsets of `D` at the integer frequency `h`. -/
@[expose] public noncomputable def exponentialProduct (D : Finset ℕ) (h : ℤ) : ℂ :=
  ∏ n ∈ D, (1 + Complex.exp (((2 * Real.pi * (h : ℝ) / n : ℝ) : ℂ) * Complex.I))

private theorem term_char {P n : ℕ} [NeZero P] (hd : n ∣ P) (h : ZMod P) :
    Complex.exp (((2 * Real.pi * (h.valMinAbs : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      ZMod.stdAddChar (((P / n : ℕ) : ZMod P) * h) := by
  have hn : n ≠ 0 := (Nat.pos_of_dvd_of_pos hd (NeZero.pos P)).ne'
  have he : (((P / n : ℕ) : ZMod P) * h) = (((P / n : ℕ) * h.valMinAbs : ℤ) : ZMod P) := by
    simp only [Int.cast_mul, Int.cast_natCast, ZMod.coe_valMinAbs]
  rw [he, ZMod.stdAddChar_coe]
  congr 1
  simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Int.cast_mul, Int.cast_natCast, Nat.cast_div_charZero hd]
  field_simp [Nat.cast_ne_zero.mpr hn, Nat.cast_ne_zero.mpr (NeZero.ne P)]

private theorem product_of_phases {P : ℕ} [NeZero P] (h : ZMod P) (s : Finset ℕ) :
    (∏ n ∈ s, ZMod.stdAddChar (((P / n : ℕ) : ZMod P) * h)) =
      ZMod.stdAddChar (((∑ n ∈ s, P / n : ℕ) : ZMod P) * h) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, sum_insert ha, Nat.cast_add, add_mul, AddChar.map_add_eq_mul, ih]

/-- If `P > 0` is a common multiple of the denominators, the sum of their exponential
product over the balanced residues modulo `P` is `P` times the number of subsets whose
integer sum of complementary divisors `P/n` is divisible by `P`. -/
public theorem sum_exponentialProduct_eq_count {P : ℕ} [NeZero P] (D : Finset ℕ)
    (hd : ∀ n ∈ D, n ∣ P) :
    (∑ h : ZMod P, exponentialProduct D h.valMinAbs) =
      (P : ℂ) * (D.powerset.filter (fun s ↦ P ∣ ∑ n ∈ s, P / n)).card := by
  classical
  have hterm (h : ZMod P) : exponentialProduct D h.valMinAbs =
      ∑ s ∈ D.powerset, ZMod.stdAddChar (((∑ n ∈ s, P / n : ℕ) : ZMod P) * h) := by
    unfold exponentialProduct
    calc
      _ = ∏ n ∈ D, (1 + ZMod.stdAddChar (((P / n : ℕ) : ZMod P) * h)) :=
        prod_congr rfl fun n hn ↦ congrArg (1 + ·) (term_char (hd n hn) h)
      _ = _ := by
        rw [prod_one_add]
        exact sum_congr rfl fun s _ ↦ product_of_phases h s
  simp_rw [hterm]
  rw [sum_comm]
  simp_rw [mul_comm ((_ : ℕ) : ZMod P), AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar P),
    ZMod.card, ZMod.natCast_eq_zero_iff, apply_ite (Nat.cast : ℕ → ℂ), Nat.cast_zero]
  rw [sum_ite]
  simp [nsmul_eq_mul, mul_comm]

private theorem unit_mass_of_divisible {P : ℕ} [NeZero P] {s : Finset ℕ} (hs : s.Nonempty)
    (hd : ∀ n ∈ s, n ∣ P) (hm : (∑ n ∈ s, (n : ℝ)⁻¹) < 2)
    (hdiv : P ∣ ∑ n ∈ s, P / n) : (∑ n ∈ s, (n : ℝ)⁻¹) = 1 := by
  obtain ⟨k, hk⟩ := hdiv
  have he : ((∑ n ∈ s, P / n : ℕ) : ℝ) = P * ∑ n ∈ s, (n : ℝ)⁻¹ := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_congr rfl fun n hn ↦ by rw [Nat.cast_div_charZero (hd n hn), div_eq_mul_inv]
  rw [hk, Nat.cast_mul] at he
  have hk' : (k : ℝ) = ∑ n ∈ s, (n : ℝ)⁻¹ :=
    mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne P)) he
  have hpos : 0 < ∑ n ∈ s, (n : ℝ)⁻¹ := sum_pos (fun n hn ↦ inv_pos.mpr (Nat.cast_pos.mpr
    (Nat.pos_of_dvd_of_pos (hd n hn) (NeZero.pos P)))) hs
  rw [← hk'] at hm hpos ⊢
  have hk0 : 0 < k := by exact_mod_cast hpos
  have hk2 : k < 2 := by exact_mod_cast hm
  exact_mod_cast (show k = 1 by omega)

/-- If `P > 0` is a common multiple, the total reciprocal sum is below two, and the sum of
real parts of the exponential products over the balanced residues exceeds `P`, a subset of
the denominators has reciprocal sum one. -/
public theorem exists_unit_subset_of_fourier_sum {P : ℕ} [NeZero P] {D : Finset ℕ}
    (hd : ∀ n ∈ D, n ∣ P) (hm : (∑ n ∈ D, (n : ℝ)⁻¹) < 2)
    (hsum : (P : ℝ) < ∑ h : ZMod P, (exponentialProduct D h.valMinAbs).re) :
    ∃ s ⊆ D, (∑ n ∈ s, (n : ℝ)⁻¹) = 1 := by
  classical
  by_contra! hno
  have hsing : (D.powerset.filter (fun s ↦ P ∣ ∑ n ∈ s, P / n)) = {∅} := by
    ext s
    constructor
    · intro h
      obtain ⟨hs, hdiv⟩ := mem_filter.mp h
      have hsub := mem_powerset.mp hs
      rcases s.eq_empty_or_nonempty with rfl | hne
      · simp
      exact (hno s hsub (unit_mass_of_divisible hne (fun n hn ↦ hd n (hsub hn))
        ((sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ ↦ by positivity)).trans_lt hm) hdiv)).elim
    · intro h
      obtain rfl := mem_singleton.mp h
      simp
  have he := congrArg Complex.re (sum_exponentialProduct_eq_count D hd)
  rw [hsing, card_singleton, Nat.cast_one, mul_one, Complex.natCast_re, Complex.re_sum] at he
  exact hsum.ne he.symm

end MathlibExt.NumberTheory.CrootUnitFractions
