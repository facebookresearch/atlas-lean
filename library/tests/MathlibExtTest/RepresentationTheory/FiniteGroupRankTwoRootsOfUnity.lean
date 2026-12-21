/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.FiniteGroupRankTwoRootsOfUnity
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Tests of the rank-two determinant theorem on a swap in two characteristics. -/

open Matrix Polynomial

private abbrev C₂ := Multiplicative (ZMod 2)

private lemma cardC₂ : Fintype.card C₂ = 2 := by
  change Fintype.card (ZMod 2) = 2
  exact ZMod.card 2

private def swapMatrix (R : Type*) [CommRing R] : Matrix (Fin 2) (Fin 2) R := !![0, 1; 1, 0]

private lemma swapMatrix_mul_self (R : Type*) [CommRing R] : swapMatrix R * swapMatrix R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private def swap (R : Type*) [CommRing R] : GL (Fin 2) R :=
  ⟨swapMatrix R, swapMatrix R, swapMatrix_mul_self R, swapMatrix_mul_self R⟩

private lemma swap_sq (R : Type*) [CommRing R] : (swap R) ^ (2 : ℕ) = 1 := by
  apply Units.ext
  rw [pow_two]
  exact swapMatrix_mul_self R

private def swapRep (R : Type*) [CommRing R] : C₂ →* GL (Fin 2) R :=
  (ZMod.lift 2 ⟨(zpowersHom (GL (Fin 2) R) (swap R)).toAdditiveRight, by
    change Additive.ofMul ((swap R) ^ ((2 : ℕ) : ℤ)) = Additive.ofMul 1
    rw [zpow_natCast, swap_sq]⟩).toMultiplicativeLeft

private lemma swapRep_generator (R : Type*) [CommRing R] :
    (swapRep R (Multiplicative.ofAdd 1) : Matrix (Fin 2) (Fin 2) R) = swapMatrix R := by
  change ((ZMod.lift (A := Additive (GL (Fin 2) R)) 2 _ ((1 : ℤ) : ZMod 2)).toMul :
    Matrix (Fin 2) (Fin 2) R) = _
  rw [ZMod.lift_coe]
  change (↑(swap R ^ (1 : ℤ)) : Matrix (Fin 2) (Fin 2) R) = _
  rw [zpow_one]
  rfl

-- The integral example has the two distinct factors `1 - X` and `1 + X`.
private theorem swap_integral_factors :
    let M : Matrix (Fin 2) (Fin 2) ℤ := swapRep ℤ (Multiplicative.ofAdd 1)
    det (1 - (X : ℤ[X]) • M.map C) = (1 - X) * (1 + X) ∧
    (1 - X) * (1 + X) ∈ boundedRootUnityFactors ℤ 2 := by
  have hs : (X ^ Fintype.card C₂ - 1 : ℤ[X]).Splits := by
    rw [cardC₂, show (X ^ 2 - 1 : ℤ[X]) = (X - C (1 : ℤ)) * (X - C (-1 : ℤ)) by
      simp only [map_one, map_neg]
      ring]
    exact (Splits.X_sub_C _).mul (Splits.X_sub_C _)
  obtain ⟨a, b, ha, _, hfactor, htrace, _, hbound⟩ :=
    exists_det_one_sub_mul_X_factor_of_finite_group (swapRep ℤ) (Multiplicative.ofAdd 1) hs
  rw [swapRep_generator, swapMatrix, trace_fin_two_of, zero_add] at htrace
  have hb : b = -a := by omega
  have hsq : C a * C a = 1 := by
    rw [← map_mul, ← pow_two, ← cardC₂, ha, map_one]
  have h : (↑(swapRep ℤ (Multiplicative.ofAdd 1)) : Matrix (Fin 2) (Fin 2) ℤ).charpolyRev =
      (1 - X) * (1 + X) := by
    rw [hfactor, hb, map_neg]
    calc
      _ = 1 - (C a * C a) * X ^ 2 := by ring
      _ = _ := by rw [hsq, one_mul]; ring
  exact ⟨h, h ▸ hbound 2 cardC₂.le⟩

-- In characteristic two the swap is still nonidentity, but the factors coincide.
private theorem swap_characteristic_two_factors :
    let M : Matrix (Fin 2) (Fin 2) (ZMod 2) := swapRep (ZMod 2) (Multiplicative.ofAdd 1)
    M ≠ 1 ∧ det (1 - (X : (ZMod 2)[X]) • M.map C) = (1 - X) ^ 2 := by
  have htwo : (2 : ZMod 2) = 0 := by decide
  have htwoP : (2 : (ZMod 2)[X]) = 0 := by simpa only [map_ofNat, map_zero] using congrArg C htwo
  have hs : (X ^ Fintype.card C₂ - 1 : (ZMod 2)[X]).Splits := by
    rw [cardC₂, show (X ^ 2 - 1 : (ZMod 2)[X]) = (X - C (1 : ZMod 2)) ^ 2 by
      simp only [map_one]
      calc
        _ = X ^ 2 + 1 - (2 : (ZMod 2)[X]) := by ring
        _ = X ^ 2 + 1 - 2 * X := by rw [htwoP, zero_mul]
        _ = _ := by ring]
    exact (Splits.X_sub_C _).pow 2
  obtain ⟨a, b, ha, hb, hfactor, _, _, _⟩ :=
    exists_det_one_sub_mul_X_factor_of_finite_group (swapRep (ZMod 2)) (Multiplicative.ofAdd 1) hs
  have hroot (x : ZMod 2) (hx : x ^ Fintype.card C₂ = 1) : x = 1 := by
    rw [cardC₂] at hx
    have hzero : (x - 1) ^ 2 = 0 := by
      calc
        _ = x ^ 2 + 1 - 2 * x := by ring
        _ = 0 := by rw [hx, ← two_mul, mul_one, htwo, zero_mul, sub_zero]
    by_contra hne
    exact (pow_ne_zero 2 (sub_ne_zero.mpr hne)) hzero
  dsimp only
  constructor
  · intro hm
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (ZMod 2) ↦ M 0 1) hm
    simp [swapRep_generator, swapMatrix] at hij
  · change (swapRep (ZMod 2) (Multiplicative.ofAdd 1) :
      Matrix (Fin 2) (Fin 2) (ZMod 2)).charpolyRev = _
    rw [hfactor, hroot a ha, hroot b hb, map_one, one_mul, pow_two]
