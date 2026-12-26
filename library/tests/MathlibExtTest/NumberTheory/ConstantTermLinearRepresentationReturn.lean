/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ConstantTermLinearRepresentationStep
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace MetaMathlibExt
open AddMonoidAlgebra

-- Rank zero and m = 0 still give one coordinate. At p = 3, the constant -1 satisfies
-- the dilation identity integrally, and an odd exponent must become even modulo 9.
example :
    let P : AddMonoidAlgebra ℤ (Fin 0 → ℤ) := single 0 (-1)
    ∃ t, ∀ n : ℕ, ∃ j < 3 ^ t, (P ^ (3 ^ t * n + j)).coeff 0 ≡ 1 [ZMOD 9] := by
  intro P
  have hP (i : Fin 0 → ℤ) : (P ^ 3).coeff i ≡
      (mapDomain (fun e => (3 : ℕ) • e) P).coeff i [ZMOD (3 : ℤ) ^ 2] := by
    simp only [P, single_pow, mapDomain_single, smul_zero]
    norm_num
  have hm : laurentDeg P ≤ 0 + 1 := (laurentDeg_le_iff _ _).2 fun _ _ t => t.elim0
  obtain ⟨t, ht⟩ := exists_sigma_pow_V_contains_V_zero_tilde Nat.prime_three P hP 0 hm
  refine ⟨t, fun n => ?_⟩
  have hu : ¬ (3 : ℤ) ∣ (P ^ n).coeff 0 := by
    simp only [P, single_pow, smul_zero, coeff_single, Finsupp.single_eq_same]
    intro h
    have hu : IsUnit ((-1 : ℤ) ^ n) := (isUnit_one.neg).pow n
    have h3 : ¬ IsUnit (3 : ℤ) := by decide
    exact h3 (isUnit_of_dvd_unit h hu)
  obtain ⟨j, hj, he⟩ := ht n hu
  refine ⟨j, hj, ?_⟩
  simpa using he 0 (Fintype.mem_piFinset.mpr fun t => t.elim0)

-- At exponent zero the congruences are modulo one, even when the polynomial is zero.
example :
    let P : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := 0
    ∃ t, ∀ n : ℕ, ¬ (2 : ℤ) ∣ (P ^ n).coeff 0 → ∃ j < 2 ^ t,
      ∀ i ∈ Fintype.piFinset (fun _ : Fin 1 => Finset.Icc (-1 : ℤ) 1),
        (P ^ (2 ^ t * n + j)).coeff (-i) ≡ if i = 0 then 1 else 0 [ZMOD 1] := by
  intro P
  simpa using exists_sigma_pow_V_contains_V_zero_tilde (a := 0) Nat.prime_two P
    (fun _ => by simp [Int.ModEq]) 1 (by simp [P, laurentDeg])

-- For P = (1 + x⁻¹)², the -1 coordinate at n = 1 vanishes modulo 2 but not modulo 4.
-- Appending the binary zero (n = 2) resets all three coordinates in the box modulo 4.
example :
    let x : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single (fun _ => -1) 1
    let P := (1 + x) ^ 2
    (∀ i, (P ^ 2).coeff i ≡ (mapDomain (fun e => (2 : ℕ) • e) P).coeff i [ZMOD 4]) ∧
      P.coeff (fun _ => -1) ≡ 0 [ZMOD 2] ∧ ¬ P.coeff (fun _ => -1) ≡ 0 [ZMOD 4] ∧
      (P ^ 2).coeff (0 : Fin 1 → ℤ) ≡ 1 [ZMOD 4] ∧ (P ^ 2).coeff (fun _ => -1) ≡ 0 [ZMOD 4] ∧
      (P ^ 2).coeff (fun _ => 1) ≡ 0 [ZMOD 4] := by
  intro x P
  have hP : P = 1 + x + x + x ^ 2 := by dsimp [P]; ring
  have h2 : P ^ 2 = (1 + x ^ 2 + x ^ 2 + x ^ 4) + (x + x ^ 2 + x ^ 3) * (4 : ℕ) := by
    dsimp only [P]; push_cast; ring
  have dil (n : ℕ) : mapDomain (fun e => (2 : ℕ) • e) (x ^ n) = x ^ (2 * n) := by
    simp only [x, single_pow, mapDomain_single, one_pow, mul_smul]
  have hd := dil 1
  simp only [pow_one, Nat.mul_one] at hd
  have oneDil : mapDomain (fun j => (2 : ℕ) • j) (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) = 1 := by
    rw [one_def, mapDomain_single, smul_zero]
  constructor
  · intro i
    rw [h2, hP, mapDomain_add, mapDomain_add, mapDomain_add, oneDil, hd, dil, coeff_add,
      Finsupp.add_apply, coeff_mul_natCast]
    apply Int.modEq_iff_dvd.mpr
    exact ⟨-((x + x ^ 2 + x ^ 3).coeff i), by ring⟩
  · have oneCoeff (i : Fin 1 → ℤ) :
        (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)).coeff i = if (0 : Fin 1 → ℤ) = i then 1 else 0 := by
      rw [one_def, coeff_single, Finsupp.single_apply]
      exact ite_cond_congr (propext eq_comm)
    have xcoeff (n : ℕ) (i : Fin 1 → ℤ) :
        (x ^ n).coeff i = if -(n : ℤ) = i 0 then 1 else 0 := by
      have ex : n • (fun _ : Fin 1 => (-1 : ℤ)) = fun _ => -(n : ℤ) := by
        funext k
        change n • (-1 : ℤ) = -↑n
        simp
      simp only [x, single_pow, coeff_single, Finsupp.single_apply, one_pow, ex, funext_iff,
        Fin.forall_fin_one]
      exact ite_cond_congr (propext eq_comm)
    have xone := xcoeff 1
    simp only [pow_one, Nat.cast_one] at xone
    rw [h2, hP]
    simp only [coeff_add, Finsupp.add_apply, coeff_mul_natCast, xcoeff, xone, oneCoeff]
    norm_num [funext_iff, Pi.zero_apply, Fin.forall_fin_one, Int.ModEq]

private noncomputable abbrev mon (e : ℤ) : AddMonoidAlgebra ℤ (Fin 1 → ℤ) := single (fun _ => e) 1
private noncomputable abbrev centered := mon (-1) * (mon 1 + 1) ^ 2

private theorem ct_central (n : ℕ) : (centered ^ n).coeff 0 = (n.centralBinom : ℤ) := by
  rw [centered, mul_pow, ← pow_mul, add_pow, Finset.mul_sum, coeff_sum, Finsupp.finsetSum_apply]
  rw [Finset.sum_eq_single n]
  · simp [← mul_assoc, Nat.centralBinom, mon, coeff_mul_natCast, coeff_single,
      Finsupp.single_apply, funext_iff]
  · intro k _ hk
    simp [← mul_assoc, mon, coeff_mul_natCast, coeff_single, funext_iff,
      add_eq_zero_iff_eq_neg, Ne.symm hk]
  · intro h; exact (h (Finset.mem_range.mpr (by omega))).elim

private theorem mon_mul (e f : ℤ) : mon e * mon f = mon (e + f) := by
  simp [mon, single_mul_single, Pi.add_def]

private theorem expanded : centered = mon (-1) + 1 + 1 + mon 1 := by
  have h : mon (-1) * mon 1 = 1 := by rw [mon_mul]; rfl
  dsimp only [centered]
  linear_combination (mon 1 + 2) * h

private theorem centered_dilation (i : Fin 1 → ℤ) : (centered ^ 2).coeff i ≡
    (mapDomain (fun e => (2 : ℕ) • e) centered).coeff i [ZMOD 4] := by
  have h : mon (-1) * mon 1 = 1 := by rw [mon_mul]; rfl
  have sq : centered ^ 2 = mon (-1) ^ 2 + 1 + 1 + mon 1 ^ 2 +
      (mon (-1) + 1 + mon 1) * (4 : ℕ) := by
    rw [expanded]; push_cast; linear_combination 2 * h
  have dil (e : ℤ) : mapDomain (fun j => (2 : ℕ) • j) (mon e) = mon e ^ 2 := by
    simp only [mon, mapDomain_single, single_pow, one_pow]
  have oneDil : mapDomain (fun j => (2 : ℕ) • j) (1 : AddMonoidAlgebra ℤ (Fin 1 → ℤ)) = 1 := by
    rw [one_def, mapDomain_single, smul_zero]
  rw [sq, expanded, mapDomain_add, mapDomain_add, mapDomain_add, oneDil, dil, dil, coeff_add,
    Finsupp.add_apply, coeff_mul_natCast]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨-((mon (-1) + 1 + mon 1).coeff i), by ring⟩

-- A nonzero residue mod 4 need not be a unit: P = x⁻¹(1+x)² has constant term 2;
-- every positive power has even constant coefficient, so no suffix can return it to 1.
example : laurentDeg centered ≤ 1 + 1 ∧ (∀ i, (centered ^ 2).coeff i ≡
      (mapDomain (fun e => (2 : ℕ) • e) centered).coeff i [ZMOD 4]) ∧
    ¬ centered.coeff 0 ≡ 0 [ZMOD 4] ∧
    ∀ t j : ℕ, ¬ (centered ^ (2 ^ t * 1 + j)).coeff 0 ≡ 1 [ZMOD 4] := by
  refine ⟨?_, centered_dilation, ?_, fun t j he => ?_⟩
  · apply (laurentDeg_le_iff _ _).mpr
    intro i hi k
    by_contra! h
    have hneg : (fun _ : Fin 1 => (-1 : ℤ)) ≠ i := fun e => by subst i; norm_num at h
    have h₀ : (0 : Fin 1 → ℤ) ≠ i := fun e => by subst i; norm_num at h
    have hpos : (fun _ : Fin 1 => (1 : ℤ)) ≠ i := fun e => by subst i; norm_num at h
    apply Finsupp.mem_support_iff.mp hi
    simp only [expanded, mon, one_def, coeff_add, Finsupp.add_apply, coeff_single,
      Finsupp.single_apply, Ne.symm hneg, Ne.symm h₀, Ne.symm hpos, ite_false, zero_add]
  · rw [← pow_one centered, ct_central]; decide
  · have hpos : 0 < 2 ^ t * 1 + j := by positivity
    have h := Nat.two_dvd_centralBinom_of_one_le hpos
    rw [ct_central, Int.modEq_iff_dvd] at he
    obtain ⟨k, hk⟩ := h
    rw [hk, Nat.cast_mul, Nat.cast_ofNat] at he
    omega

end MetaMathlibExt
