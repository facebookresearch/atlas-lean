/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **All subset-retention correlations determine the individual absolute Walsh spectrum.**
Draw $x$ uniformly on the cube, keep its coordinates in $R$, and independently resample the
others with independent fair bits. For a real cube score $f$, let $Z_f(R)$ be its correlation
with the redrawn score: the uncentred expectation of their product. Then $Z_f(R)$
is the total Fourier energy over subsets of $R$. Subtracting the energies of the proper
subsets recovers $\widehat f(R)^2$. Hence two scores agree in every such test exactly when
they have the same magnitude at every frequency; individual signs are not determined.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.28, p. 88, defines the projection obtained by averaging over
unobserved coordinates and asks for its Fourier expansion. The criterion for two tables to agree
on every subset-retention stability, and recovery of individual squared coefficients by
subtraction over proper subsets, are proved here. -/
theorem subset_retention_phase_identification {n : ℕ} (f g : BoolCube n → ℝ) :
    let mix := fun (R : Finset (Fin n)) (x y : BoolCube n) i => if i∈R then x i else y i
    let Z := fun (h : BoolCube n → ℝ) R => 𝔼 x,h x*(𝔼 y,h (mix R x y))
    (∀ R, Z f R = ∑ S ∈ R.powerset,boolFourierCoeff n f S^2) ∧
      (∀ R, boolFourierCoeff n f R^2=Z f R-∑ S∈R.ssubsets,boolFourierCoeff n f S^2) ∧
      ((∀ R,Z f R=Z g R) ↔ ∀ S, |boolFourierCoeff n f S|=|boolFourierCoeff n g S|) := by
  classical
  intro mix Z
  have average R S x : (𝔼 y,cubeChi n S (mix R x y))=if S ⊆ R then cubeChi n S x else 0 := by
    by_cases sub : S⊆R
    · have e y : cubeChi n S (mix R x y)=cubeChi n S x := by
        apply prod_congr rfl; intro i hi; simp [mix,sub hi]
      simp_rw [e,Fintype.expect_const,ite_eq_left sub]
    · obtain ⟨i,hi,hr⟩ := not_subset.mp sub
      have commute y : mix R x (flipCoord y i)=flipCoord (mix R x y) i := by
        funext j; by_cases eq : j=i
        · subst j; simp [mix,hr]
        · simp [mix,flipCoord_apply_of_ne _ eq]
      have neg := expect_comp_flipCoord (fun y => cubeChi n S (mix R x y)) i
      simp_rw [commute,cubeChi_flipCoord,ite_eq_left hi,expect_neg_distrib] at neg
      rw [ite_eq_right sub]; linarith only [neg]
  have restricted h R x : (𝔼 y,h (mix R x y))=
      ∑ S,(if S⊆R then boolFourierCoeff n h S else 0)*cubeChi n S x := by
    conv_lhs => enter [2,y]; rw [←sum_boolFourierCoeff_mul_cubeChi h (mix R x y)]
    rw [expect_sum_comm]; simp_rw [←mul_expect,average]; apply sum_congr rfl; intro S _
    split_ifs <;> ring
  have formula h R : Z h R=∑ S ∈ R.powerset,boolFourierCoeff n h S^2 := by
    dsimp only [Z]; simp_rw [restricted]; rw [expect_mul_eq_sum_boolFourierCoeff_mul]
    simp_rw [boolFourierCoeff_sum_mul_cubeChi,mul_ite,mul_zero,←sq]; rw [←sum_filter]
    congr 1; ext S; simp
  have recover h R : boolFourierCoeff n h R^2=Z h R-∑ S∈R.ssubsets,boolFourierCoeff n h S^2 := by
    rw [formula]
    have v := sum_erase_add R.powerset (fun S => boolFourierCoeff n h S^2)
      (mem_powerset.mpr (Subset.rfl : R⊆R))
    change _=_-∑ S∈R.powerset.erase R,boolFourierCoeff n h S^2; linarith only [v]
  refine ⟨formula f,recover f,?_⟩; constructor
  · intro eq S; apply (sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _)).mp; rw [sq_abs,sq_abs]
    induction S using Finset.strongInductionOn with
    | _ S ih =>
      rw [recover f S,recover g S,eq S]; congr 1
      exact sum_congr rfl (fun T ht => ih T (mem_ssubsets.mp ht))
  · intro eq R; rw [formula,formula]; apply sum_congr rfl; intro S _
    rw [←sq_abs (boolFourierCoeff n f S),eq,sq_abs]

end BooleanCube
