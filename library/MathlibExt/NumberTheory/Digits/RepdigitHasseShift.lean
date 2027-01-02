/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.Digits.RepdigitRothMatrix
public import Mathlib.Data.Int.ModEq

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic

/-!
# Integral shift of a Hasse evaluation at reciprocals

Clear the evaluation at 1/z coordinate by coordinate. Shifting each binomial
expansion to the same Y allows us to use the residue equations at low indices
and divisibility of the differences Y − z at high indices.
-/

noncomputable section

open Finset

namespace MathlibExt.NumberTheory.NearRepdigit

variable {m l : ℕ} {r : Fin m → ℕ} {C : ℤ}

/-- The integer obtained from a Hasse evaluation at reciprocals by clearing
the denominators, with complementary degrees as exponents. -/
@[expose] public def cleared (a : Coefficients r l C) (z e : Fin m → ℕ) : ℤ :=
  ∑ j, a.coeff j * (chooseProd j e * ∏ i, (z i : ℤ) ^ (r i - (j i : ℕ)))

private def shifted (a : Coefficients r l C) (Y : ℤ) (h : Box r) : ℤ :=
  ∑ j, a.coeff j * chooseProd j (coords h) * Y ^ gap j

private lemma shift_one (e j r : ℕ) (hj : j ≤ r) (x y : ℤ) :
    (j.choose e : ℤ) * x ^ (r - j) * y ^ (r - e) =
      ∑ h : Fin (r + 1), (j.choose h : ℤ) * (h.val.choose e) *
        y ^ (r - j) * (y - x) ^ (h.val - e) * x ^ (r - h.val) := by
  rw [Fin.sum_univ_eq_sum_range (fun h ↦ (j.choose h : ℤ) * h.choose e *
    y ^ (r - j) * (y - x) ^ (h - e) * x ^ (r - h))]
  rcases lt_or_ge j e with he | he
  · rw [Nat.choose_eq_zero_of_lt he, Nat.cast_zero, zero_mul, zero_mul]
    symm
    refine sum_eq_zero fun h _ ↦ ?_
    rcases lt_or_ge j h with h' | h'
    · simp [Nat.choose_eq_zero_of_lt h']
    · simp [Nat.choose_eq_zero_of_lt (h'.trans_lt he)]
  have hy : y ^ (r - e) = ((y - x) + x) ^ (j - e) * y ^ (r - j) := by
    rw [sub_add_cancel, ← pow_add, show j - e + (r - j) = r - e by omega]
  rw [hy, add_pow, ← mul_assoc, mul_sum, sum_mul]
  have sub : Icc e j ⊆ range (r + 1) := by
    intro h
    simp only [mem_Icc, mem_range]
    omega
  rw [← sum_subset sub (by
    intro h _ he'
    simp only [mem_Icc] at he'
    rcases lt_or_ge h e with hh | hh
    · simp [Nat.choose_eq_zero_of_lt hh]
    · simp [Nat.choose_eq_zero_of_lt (show j < h by omega)])]
  refine sum_bij' (fun u _ ↦ u + e) (fun h _ ↦ h - e) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_range, mem_Icc] at *
    omega
  · intro h hh
    simp only [mem_range, mem_Icc] at *
    omega
  · intro u _
    omega
  · intro h hh
    simp only [mem_Icc] at hh
    omega
  · intro u hu
    simp only [mem_range] at hu
    have h1 : (j.choose (u + e) : ℤ) * (u + e).choose e =
        (j.choose e : ℤ) * (j - e).choose u := by
      exact_mod_cast (by simpa using (Nat.choose_mul (n := j) (Nat.le_add_left e u)) :
        j.choose (u + e) * (u + e).choose e = j.choose e * (j - e).choose u)
    rw [h1, Nat.add_sub_cancel, show r - (u + e) = r - j + (j - e - u) by omega, pow_add]
    ring

private lemma shift_all (a : Coefficients r l C) (z e : Fin m → ℕ) (Y : ℤ) :
    Y ^ (∑ i, (r i - e i)) * cleared a z e =
      ∑ h, shifted a Y h * chooseProd h e *
        (∏ i, (Y - z i) ^ ((h i : ℕ) - e i)) * ∏ i, (z i : ℤ) ^ (r i - (h i : ℕ)) := by
  simp only [cleared, shifted, mul_sum, sum_mul]
  rw [sum_comm (s := (univ : Finset (Box r))) (t := (univ : Finset (Box r)))]
  refine sum_congr rfl fun j _ ↦ ?_
  have hp := prod_congr (s₁ := univ) rfl fun i _ ↦
    shift_one (e i) (j i) (r i) (Nat.le_of_lt_succ (j i).isLt) (z i) Y
  rw [Fintype.prod_sum] at hp
  simp only [prod_mul_distrib, prod_pow_eq_pow_sum] at hp
  rw [mul_left_comm, mul_comm (Y ^ _), chooseProd, hp, mul_sum]
  refine sum_congr rfl fun h _ ↦ ?_
  unfold chooseProd coords gap
  ring

private lemma low_dvd (a : Coefficients r l C) (hl : 0 < l) {Y d : ℤ}
    (hY : Y ^ l ≡ C [ZMOD d]) (h : Box r) (hw : weight r (coords h) < threshold m) :
    d ∣ shifted a Y h := by
  have hz : (∑ j, ∑ s : Fin l, residueEntry C h s j * a.coeff j * Y ^ s.val) = 0 := by
    rw [sum_comm]
    refine sum_eq_zero fun s _ ↦ ?_
    rw [← sum_mul, a.residue _ hw, zero_mul]
  apply Int.modEq_zero_iff_dvd.mp
  rw [← hz]
  refine Int.ModEq.sum fun j _ ↦ ?_
  let s : Fin l := ⟨gap j % l, Nat.mod_lt _ hl⟩
  rw [sum_eq_single s]
  · rw [residueEntry, ite_eq_left (show gap j % l = s.val from rfl)]
    have he : Y ^ gap j = (Y ^ l) ^ (gap j / l) * Y ^ s.val := by
      rw [← pow_mul, ← pow_add, show l * (gap j / l) + s.val = gap j from Nat.div_add_mod _ _]
    rw [he]
    apply ((Int.ModEq.mul_left _ ((hY.pow _).mul (Int.ModEq.refl _)))).trans
    unfold Int.ModEq
    congr 1
    ring
  · intro t _ ht
    have hne : gap j % l ≠ t.val := fun he ↦ ht (Fin.ext he.symm)
    simp [residueEntry, hne]
  · simp

private lemma high_dvd {B : ℕ} {Y : ℤ} {u z e : Fin m → ℕ} (h : Box r)
    (hz : ∀ i, (10 : ℤ) ^ u i ∣ Y - z i)
    (hb : e ≤ coords h → B ≤ ∑ i, u i * ((h i : ℕ) - e i)) :
    (10 : ℤ) ^ B ∣ chooseProd h e * ∏ i, (Y - z i) ^ ((h i : ℕ) - e i) := by
  by_cases he : e ≤ coords h
  · apply dvd_mul_of_dvd_right
    apply (pow_dvd_pow (10 : ℤ) (hb he)).trans
    rw [← prod_pow_eq_pow_sum]
    refine prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd (hz i) _
  · obtain ⟨i, hi⟩ := not_forall.mp (show ¬ ∀ i, e i ≤ (h i : ℕ) from he)
    have hzero : chooseProd h e = 0 := by
      exact prod_eq_zero (mem_univ i) (by rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi),
        Nat.cast_zero])
    rw [hzero, zero_mul]
    exact dvd_zero _

private lemma cleared_ne_zero (a : Coefficients r l C) {z e : Fin m → ℕ}
    (hz : ∀ i, 0 < z i)
    (hne : (∑ j, (a.coeff j : ℚ) * ∏ i,
      (Nat.choose (j i) (e i) : ℚ) * (z i : ℚ)⁻¹ ^ ((j i : ℕ) - e i)) ≠ 0) :
    cleared a z e ≠ 0 := by
  have he : (cleared a z e : ℚ) = (∑ j, (a.coeff j : ℚ) * ∏ i,
      (Nat.choose (j i) (e i) : ℚ) * (z i : ℚ)⁻¹ ^ ((j i : ℕ) - e i)) *
      ∏ i, (z i : ℚ) ^ (r i - e i) := by
    unfold cleared chooseProd
    push_cast
    rw [sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← prod_mul_distrib, ← prod_mul_distrib]
    refine congrArg _ (prod_congr rfl fun i _ ↦ ?_)
    rcases lt_or_ge (j i : ℕ) (e i) with hj | hj
    · simp [Nat.choose_eq_zero_of_lt hj]
    · have hi : (z i : ℚ) ≠ 0 := by exact_mod_cast (hz i).ne'
      have hji := (j i).isLt
      rw [mul_assoc, inv_pow, show r i - e i = ((j i : ℕ) - e i) + (r i - j i) by omega,
        pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ hi)]
  have hp : (∏ i, (z i : ℚ) ^ (r i - e i)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero _ (by exact_mod_cast (hz i).ne')
  exact fun h ↦ mul_ne_zero hne hp (by rw [← he, h, Int.cast_zero])

/-- For positive l and nonzero C, take a nonzero Hasse evaluation at the
reciprocals of positive integers z. Suppose Y is an l-th root of C modulo
10^B, with Y − zᵢ divisible by 10^uᵢ. If every high index above e contributes
at least B powers of ten, then the cleared evaluation times C to the total
degree is nonzero and divisible by 10^B. -/
public theorem shift_divisibility (a : Coefficients r l C) {z e u : Fin m → ℕ}
    {B : ℕ} {Y : ℤ} (hl : 0 < l) (hC : C ≠ 0) (hz : ∀ i, 0 < z i)
    (hne : (∑ j, (a.coeff j : ℚ) * ∏ i,
      (Nat.choose (j i) (e i) : ℚ) * (z i : ℚ)⁻¹ ^ ((j i : ℕ) - e i)) ≠ 0)
    (hY : Y ^ l ≡ C [ZMOD (10 : ℤ) ^ B])
    (hd : ∀ i, (10 : ℤ) ^ u i ∣ Y - z i)
    (hb : ∀ h : Box r, threshold m ≤ weight r (coords h) →
      e ≤ coords h → B ≤ ∑ i, u i * ((h i : ℕ) - e i)) :
    C ^ (∑ i, r i) * cleared a z e ≠ 0 ∧
      (10 : ℤ) ^ B ∣ C ^ (∑ i, r i) * cleared a z e := by
  refine ⟨mul_ne_zero (pow_ne_zero _ hC) (cleared_ne_zero a hz hne), ?_⟩
  have hs : (10 : ℤ) ^ B ∣ Y ^ (∑ i, (r i - e i)) * cleared a z e := by
    rw [shift_all]
    refine dvd_sum fun h _ ↦ dvd_mul_of_dvd_left ?_ _
    rcases lt_or_ge (weight r (coords h)) (threshold m) with hw | hw
    · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (low_dvd a hl hY h hw) _) _
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right (high_dvd h hd (hb h hw)) _
  apply ((hY.pow (∑ i, r i)).mul (Int.ModEq.refl _)).dvd_iff.mp
  rw [← pow_mul]
  apply hs.trans
  apply mul_dvd_mul_right
  exact pow_dvd_pow Y ((sum_le_sum fun _ _ ↦ Nat.sub_le _ _).trans (Nat.le_mul_of_pos_left _ hl))

end MathlibExt.NumberTheory.NearRepdigit
