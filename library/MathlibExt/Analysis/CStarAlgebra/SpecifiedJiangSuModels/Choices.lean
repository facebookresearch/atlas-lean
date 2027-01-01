/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.CStarAlgebra.SpecifiedJiangSuModels.Defs
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

/-! # Multiplicities and unitary paths for the dimension-drop system -/

namespace SpecifiedJiangSuModelsWanted

open OriginalJiangSu
open scoped ComplexOrder

private lemma remainder_pos {n p : ℕ} (hn : 1 < n) (hp : p.Prime) (h : n < p) :
    0 < p % n := by
  refine Nat.pos_of_ne_zero fun he => ?_
  exact Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero he) hn h hp

private lemma admissible (x : Pair) : Nonempty (Multiplicities x.p x.q) := by
  obtain ⟨p, q, hp, hq, hpq⟩ := x
  change Nonempty (Multiplicities p q)
  obtain ⟨k, hk, hkp⟩ := Nat.exists_infinite_primes (4 * q + 1)
  obtain ⟨l, hl, hlp⟩ := Nat.exists_infinite_primes (max (4 * p) k + 1)
  have hr := remainder_pos hq hkp (by omega)
  have hs := remainder_pos hp hlp (by omega)
  have hr' := Nat.mod_lt k (show 0 < q by omega)
  have hs' := Nat.mod_lt l (show 0 < p by omega)
  have h₀ : l * (k % q) + k * (l % p) < k * l := by
    have h₁ : 4 * (l * (k % q)) < k * l := by
      rw [mul_comm l, ← mul_assoc]
      exact Nat.mul_lt_mul_of_pos_right (by omega) hlp.pos
    have h₂ : 4 * (k * (l % p)) < k * l := by
      rw [mul_left_comm]
      exact Nat.mul_lt_mul_of_pos_left (by omega) hkp.pos
    omega
  have ht := Nat.add_sub_of_le h₀.le
  refine ⟨⟨k, l, k % q, l % p, l / p, k / q, l * (k % q), k * (l % p),
    k * l - (l * (k % q) + k * (l % p)), hkp.pos, hlp.pos, hr, hs,
    Nat.mul_pos hlp.pos hr, Nat.mul_pos hkp.pos hs, Nat.sub_pos_of_lt h₀, rfl, rfl,
    ht, ?_, ?_, ?_, ?_, ?_, hr', hs', hkp, hlp, by omega, by omega⟩⟩
  · apply Nat.add_left_cancel (n := l * (k % q))
    rw [← add_assoc, ht, mul_comm k, mul_comm q l, mul_assoc l q, ← mul_add, Nat.mod_add_div]
  · apply Nat.add_left_cancel (n := k * (l % p))
    rw [← add_assoc, add_comm (k * _), ht, mul_comm p k, mul_assoc k p, ← mul_add,
      Nat.mod_add_div]
  · rw [mul_assoc p q, ← mul_add, Nat.mod_add_div]
  · rw [mul_comm p q, mul_assoc q p, ← mul_add, Nat.mod_add_div]
  · have hpl := (Nat.coprime_of_lt_prime (show p ≠ 0 by omega) (by omega) hlp).symm
    have hkq := Nat.coprime_of_lt_prime (show q ≠ 0 by omega) (by omega) hkp
    have hkl := (Nat.coprime_primes hkp hlp).mpr (by omega)
    exact (hpq.mul_right hpl).mul_left (hkq.mul_right hkl)

-- On a finite spectrum the principal argument is continuous even if the spectrum contains -1.
private lemma unitary_path {p q : ℕ} (u : unitary (TensorMat p q)) : Joined 1 u := by
  have hfin : (spectrum ℂ (u : TensorMat p q)).Finite := by
    rw [← AlgEquiv.spectrum_eq CStarMatrix.ofMatrixStarAlgEquiv.symm]
    exact Matrix.finite_spectrum _
  have hc : ContinuousOn Complex.arg (spectrum ℂ (u : TensorMat p q)) :=
    hfin.continuousOn _
  have he : selfAdjoint.expUnitary (Unitary.argSelfAdjoint u) = u := by
    apply Subtype.ext
    rw [selfAdjoint.expUnitary_coe, Unitary.argSelfAdjoint_coe,
      ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ), ← cfc_comp_smul .., ← cfc_comp' ..]
    refine (cfc_congr ?_).trans (cfc_id' ℂ (u : TensorMat p q))
    intro z hz
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [spectrum.norm_eq_one_of_unitary u.2 hz, Complex.ofReal_one, one_mul, mul_comm] at h
    simpa [← Complex.exp_eq_exp_ℂ] using h
  exact he ▸ selfAdjoint.joined_one_expUnitary (Unitary.argSelfAdjoint u)

/-- Existence of the admissible integer data at each pair and paths joining any two unitaries
in the finite matrix algebras. -/
public theorem sourceChoices : SourceChoices where
  multiplicities_exists := admissible
  unitaries_joined _ _ u v := (unitary_path u).symm.trans (unitary_path v)

end SpecifiedJiangSuModelsWanted
