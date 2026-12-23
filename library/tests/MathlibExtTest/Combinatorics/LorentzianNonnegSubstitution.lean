/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.BivariateLorentzian
import MathlibExt.Combinatorics.LorentzianNonnegSubstitution
import MathlibExt.Combinatorics.StableLorentzian
import Mathlib.Tactic.Positivity

/-! # Nonnegative substitutions: weighted powers in degrees 0 to 4 and a mixed cubic -/

namespace MathlibExtTest.Combinatorics.LorentzianNonnegSubstitution

open MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

/-- A monomial `c x₀ᵈ` with `c ≥ 0` in one variable is stable with nonnegative coefficients, hence
Lorentzian. -/
private lemma coordinate_monomial_mem (d : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (f : H 1 d) (hf : f.1 = monomial (Finsupp.single 0 d) c) : f ∈ L 1 d := by
  classical
  refine stable_mem_L f ?_ fun m => ?_
  · by_cases h : c = 0
    · exact Or.inl (by simp [hf, h])
    right
    intro z
    rw [hf, aeval_monomial]
    simp [Finsupp.prod_single_index, h, (z 0).ne_zero]
  · rw [hf, coeff_monomial]
    split_ifs <;> simp [hc]

private noncomputable def coordinatePower (d : ℕ) : H 1 d :=
  ⟨X 0 ^ d, isHomogeneous_X_pow 0 d⟩

private lemma coordinatePower_mem (d : ℕ) : coordinatePower d ∈ L 1 d :=
  coordinate_monomial_mem d 1 zero_le_one _ X_pow_eq_monomial

private noncomputable def weightedPower (d : ℕ) : H 2 d :=
  ⟨(X 0 + (2 : ℝ) • X 1) ^ d, by
    change ((X 0 + (2 : ℝ) • X 1) ^ d : MvPolynomial (Fin 2) ℝ).IsHomogeneous d
    have h : (X 0 + (2 : ℝ) • X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      (isHomogeneous_X ℝ 0).add
        ((homogeneousSubmodule (Fin 2) ℝ 1).smul_mem (2 : ℝ) (isHomogeneous_X ℝ 1))
    simpa only [one_mul] using h.pow d⟩

private lemma weightedPower_mem (d : ℕ) : weightedPower d ∈ L 2 d := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := fun _ j => if j = 0 then 1 else 2
  refine mem_L_comp_nonneg A (fun _ j => ?_) (coordinatePower d)
    (coordinatePower_mem d) (weightedPower d) ?_
  · dsimp [A]
    split_ifs <;> norm_num
  · simp [A, coordinatePower, weightedPower, Fin.sum_univ_two]

example : IsStable (weightedPower 0).1 := (weightedPower_mem 0).1

example : IsStable (weightedPower 1).1 := (weightedPower_mem 1).1

example : IsStable (weightedPower 2).1 := (weightedPower_mem 2).1

example : IsMConvex ((weightedPower 3).1.support : Set (Fin 2 →₀ ℕ)) :=
  (weightedPower_mem 3).1.1

example (d : ℕ) (m : Fin 2 →₀ ℕ) : 0 ≤ (weightedPower (d + 3)).1.coeff m :=
  (weightedPower_mem (d + 3)).1.2 m

example (i : Fin 2) : IsStable (pderiv i (weightedPower 3).1) :=
  ((weightedPower_mem 3).2 i).1

example (i j : Fin 2) : IsStable (pderiv j (pderiv i (weightedPower 4).1)) :=
  (((weightedPower_mem 4).2 i).2 j).1

example (a : Fin 2 →₀ ℕ) :
    0 ≤ (weightedPower 0).1.coeff a ∧ 0 ≤ (weightedPower 1).1.coeff a ∧
      0 ≤ (weightedPower 2).1.coeff a :=
  ⟨(weightedPower_mem 0).2 a, (weightedPower_mem 1).2 a, (weightedPower_mem 2).2 a⟩

private noncomputable def cubicMonomial : H 2 3 :=
  ⟨X 0 ^ 2 * X 1, (isHomogeneous_X_pow 0 2).mul (isHomogeneous_X ℝ 1)⟩

private lemma cubicMonomial_mem : cubicMonomial ∈ L 2 3 := by
  classical
  open Finsupp in
  have ha (k : ℕ) :
      cubicMonomial.1.coeff (single 0 k + single 1 (3 - k)) = if k = 2 then 1 else 0 := by
    have he : cubicMonomial.1 = monomial (single 0 2 + single 1 1) 1 := by
      change X 0 ^ 2 * X 1 = _
      rw [monomial_add_single, X_pow_eq_monomial, pow_one]
    rw [he, coeff_monomial]
    by_cases hk : k = 2
    · simp [hk]
    · have hh : single (0 : Fin 2) 2 + single 1 1 ≠ single 0 k + single 1 (3 - k) := by
        intro h
        have h₀ := congrArg (fun a : Fin 2 →₀ ℕ => a 0) h
        simp [Finsupp.add_apply] at h₀
        exact hk h₀.symm
      rw [ite_eq_right hh, ite_eq_right hk]
  apply (bivariate_mem_L_iff cubicMonomial).2
  simp only [ha]
  refine ⟨fun k _ => ?_, fun k _ _ => ?_, fun i j k hij hjk _ h => ?_⟩
  · split_ifs <;> norm_num
  · by_cases h : k - 1 = 2
    · have hz : k + 1 ≠ 2 := by omega
      simp only [ite_eq_right hz, mul_zero, zero_div]
      positivity
    · simp only [ite_eq_right h, zero_mul, zero_div]
      positivity
  · by_cases hi : i = 2
    · have hk : k ≠ 2 := by omega
      simp [hi, hk] at h
    · simp [hi] at h

-- The second output variable occurs in both input linear forms.
private noncomputable def mixedCubic : H 2 3 :=
  ⟨(X 0 + X 1) ^ 2 * ((2 : ℝ) • X 1), by
    have h : (X 0 + X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      (isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)
    have hs : ((2 : ℝ) • X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
      (homogeneousSubmodule (Fin 2) ℝ 1).smul_mem (2 : ℝ) (isHomogeneous_X ℝ 1)
    exact (h.pow 2).mul hs⟩

example : mixedCubic ∈ L 2 3 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j => if i = 0 then 1 else if j = 0 then 0 else 2
  refine mem_L_comp_nonneg A ?_ cubicMonomial cubicMonomial_mem mixedCubic ?_
  · intro i j
    dsimp [A]
    split_ifs <;> norm_num
  · simp [A, cubicMonomial, mixedCubic, Fin.sum_univ_two]

end MathlibExtTest.Combinatorics.LorentzianNonnegSubstitution
