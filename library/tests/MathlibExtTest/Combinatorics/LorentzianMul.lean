/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianMul
import MathlibExt.Combinatorics.StableLorentzian
import Mathlib.Tactic.Positivity

/-! # Products of Lorentzian polynomials: tests across degrees 0 to 4 -/

set_option autoImplicit false

namespace MathlibExtTest.Combinatorics.LorentzianMul

open MvPolynomial
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

private lemma linear_mem_L {n : ℕ} (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i) :
    (⟨∑ i, c i • X i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (isHomogeneous_X ℝ i)⟩ : H n 1) ∈ L n 1 := by
  refine stable_mem_L _ ?_ fun m => ?_
  · by_cases hz : (∑ i, c i • X i : MvPolynomial (Fin n) ℝ) = 0
    · exact Or.inl hz
    right
    intro z hval
    have hex : ∃ i, c i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hz (by simp [hall])
    obtain ⟨i₀, hi₀⟩ := hex
    have him := congrArg Complex.im hval
    simp only [Function.comp_def, map_sum, map_smul, aeval_X, Complex.im_sum,
      Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.zero_im] at him
    have hpos : 0 < ∑ i, c i * (z i : ℂ).im :=
      Finset.sum_pos' (fun i _ => mul_nonneg (hc i) (z i).im_pos.le)
        ⟨i₀, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hc i₀) (Ne.symm hi₀))
          (z i₀).im_pos⟩
    linarith
  · simp only [coeff_sum, coeff_smul, smul_eq_mul, coeff_X]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (hc i) (by split_ifs <;> norm_num)

private noncomputable def linA : H 3 1 :=
  ⟨X 0 + X 1, (isHomogeneous_X ℝ 0).add (isHomogeneous_X ℝ 1)⟩

private lemma linA_mem : linA ∈ L 3 1 := by
  let c : Fin 3 → ℝ := ![1, 1, 0]
  have h := linear_mem_L c (by intro i; fin_cases i <;> norm_num [c])
  have heq : linA = ⟨∑ i, c i • X i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (isHomogeneous_X ℝ i)⟩ :=
    Subtype.ext (by simp [linA, c, Fin.sum_univ_three])
  exact heq ▸ h

private noncomputable def linB : H 3 1 :=
  ⟨X 1 + (2 : ℝ) • X 2, (isHomogeneous_X ℝ 1).add
    ((homogeneousSubmodule (Fin 3) ℝ 1).smul_mem (2 : ℝ) (isHomogeneous_X ℝ 2))⟩

private lemma linB_mem : linB ∈ L 3 1 := by
  let c : Fin 3 → ℝ := ![0, 1, 2]
  have h := linear_mem_L c (by intro i; fin_cases i <;> norm_num [c])
  have heq : linB = ⟨∑ i, c i • X i, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ (c i) (isHomogeneous_X ℝ i)⟩ :=
    Subtype.ext (by simp [linB, c, Fin.sum_univ_three])
  exact heq ▸ h

private noncomputable def quadAB : H 3 2 := ⟨linA.1 * linB.1, linA.2.mul linB.2⟩

private lemma quadAB_mem : quadAB ∈ L 3 2 :=
  mem_L_mul linA linA_mem linB linB_mem quadAB rfl

example : IsStable quadAB.1 ∧ ∀ m, 0 ≤ quadAB.1.coeff m := quadAB_mem

private noncomputable def quarticSq : H 3 4 := ⟨quadAB.1 * quadAB.1, quadAB.2.mul quadAB.2⟩

private lemma quarticSq_mem : quarticSq ∈ L 3 4 :=
  mem_L_mul quadAB quadAB_mem quadAB quadAB_mem quarticSq rfl

example : IsMConvex (quarticSq.1.support : Set (Fin 3 →₀ ℕ)) ∧
    (∀ m, 0 ≤ quarticSq.1.coeff m) ∧
    (∀ i : Fin 3, IsMConvex ((pderiv i quarticSq.1).support : Set (Fin 3 →₀ ℕ))) :=
  ⟨quarticSq_mem.1.1, quarticSq_mem.1.2, fun i => (quarticSq_mem.2 i).1.1⟩

private noncomputable def constTwo (n : ℕ) : H n 0 :=
  ⟨C 2, isHomogeneous_C (Fin n) (2 : ℝ)⟩

private lemma constTwo_mem (n : ℕ) : constTwo n ∈ L n 0 := by
  refine ⟨Or.inr fun z => by simp [constTwo], fun m => ?_⟩
  simp [constTwo, coeff_C]
  split_ifs <;> norm_num

example : (⟨(constTwo 0).1 * (constTwo 0).1,
    (constTwo 0).2.mul (constTwo 0).2⟩ : H 0 0) ∈ L 0 0 :=
  mem_L_mul (constTwo 0) (constTwo_mem 0) (constTwo 0) (constTwo_mem 0) _ rfl

example : (⟨(constTwo 3).1 * quadAB.1, (constTwo 3).2.mul quadAB.2⟩ : H 3 2) ∈ L 3 2 :=
  mem_L_mul (constTwo 3) (constTwo_mem 3) quadAB quadAB_mem _ rfl

example : (⟨(0 : H 3 1).1 * quadAB.1, (0 : H 3 1).2.mul quadAB.2⟩ : H 3 3) ∈ L 3 3 := by
  let z : H 3 1 := 0
  have hz0 : z.1 = 0 := rfl
  exact mem_L_mul z ⟨Or.inl hz0, fun m => by simp [hz0]⟩ quadAB quadAB_mem _ rfl

end MathlibExtTest.Combinatorics.LorentzianMul
