/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.LorentzianProduct

open MvPolynomial UpperHalfPlane
open MathlibExt.Combinatorics.LorentzianPolynomialsWanted.LorentzianPolynomials
open MathlibExt.Combinatorics.LorentzianToolboxWanted

-- Both factors use the same variables; the two mixed terms coincide on the diagonal.
example : (⟨(X 0 + X 1) ^ 2, by simpa using
    ((isHomogeneous_X ℝ (0 : Fin 2)).add (isHomogeneous_X ℝ 1)).pow 2⟩ : H 2 2) ∈ L 2 2 := by
  let f : H 2 1 := ⟨X 0 + X 1, (isHomogeneous_X ℝ _).add (isHomogeneous_X ℝ _)⟩
  have hf : f ∈ L 2 1 := by
    refine ⟨Or.inr fun z => ?_, fun m => ?_⟩
    · apply ne_of_apply_ne Complex.im
      simpa [f, Function.comp_def] using (add_pos (z 0).im_pos (z 1).im_pos).ne'
    · simp only [f, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, MvPolynomial.coeff_X]
      split_ifs <;> norm_num
  exact mem_L_mul f hf f hf _ (sq _)

-- A cubic factor need not be stable to multiply it by a coordinate variable.
example {n : ℕ} (f : H n 3) (hf : f ∈ L n 3) (i : Fin n) :
    (⟨f.1 * X i, f.2.mul (isHomogeneous_X ℝ i)⟩ : H n 4) ∈ L n 4 := by
  let g : H n 1 := ⟨X i, isHomogeneous_X ℝ i⟩
  have hg : g ∈ L n 1 := by
    refine ⟨Or.inr (fun z => by simpa [g] using (z i).ne_zero), fun m => ?_⟩
    simp only [g, MvPolynomial.coeff_X]
    split <;> norm_num
  exact mem_L_mul f hf g hg _ rfl

-- A degree-zero factor gives nonnegative scalar multiplication, including the zero scalar.
example {n d : ℕ} (c : ℝ) (hc : 0 ≤ c) (f : H n d) (hf : f ∈ L n d) :
    (⟨c • f.1, (homogeneousSubmodule (Fin n) ℝ d).smul_mem c f.2⟩ : H n d) ∈ L n d := by
  let g : H n 0 := ⟨C c, isHomogeneous_C _ c⟩
  have hg : g ∈ L n 0 := by
    refine ⟨?_, fun m => ?_⟩
    · by_cases hz : c = 0
      · exact Or.inl (by simp [g, hz])
      · exact Or.inr fun z => by simpa [g] using hz
    · simp only [g, coeff_C]
      exact ite_nonneg hc le_rfl
  apply mem_L_mul f hf g hg
  simp [g, smul_eq_C_mul, mul_comm]
