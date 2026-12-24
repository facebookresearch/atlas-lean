/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **The wrong-sign Walsh energy is the cost of enforcing a translation symmetry.**
For translation by $z$ choose $a\in\{-1,1\}$ and impose $g(xz)=ag(x)$. The unique closest
table to $f$ in uniform mean square is $(f(x)+af(xz))/2$. Its error is the sum of the
squared Walsh coefficients at frequencies with $\chi_S(z)\ne a$. Thus a table has the
prescribed symmetry exactly when every such coefficient vanishes.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 3.25, p. 78, gives the Walsh coefficients after translation. The
nearest invariant and anti-invariant real scores for a fixed translation and their exact squared
errors are proved here; no subgroup dimension formula is claimed. -/
theorem walsh_translation_period_distance {n : ℕ} (f : BoolCube n → ℝ) (z : BoolCube n)
    (a : ℝ) (ha : a = 1 ∨ a = -1) :
    let shift := fun (g : BoolCube n → ℝ) x => g (cubeMul x z)
    let P := fun x => (f x+a*shift f x)/2
    let err := fun g h : BoolCube n → ℝ => 𝔼 x, (g x-h x)^2
    let B := (univ : Finset (Finset (Fin n))).filter fun S => cubeChi n S z ≠ a
    (∀ x, shift P x=a*P x) ∧ err f P = ∑ S ∈ B, boolFourierCoeff n f S^2 ∧
      (∀ g, (∀ x, shift g x=a*g x) → err f g=err f P+err P g ∧ (err f g=err f P ↔ g=P)) ∧
      ((∀ x, shift f x=a*f x) ↔ ∀ S ∈ B, boolFourierCoeff n f S=0) := by
  classical
  intro shift P err B
  have shifted g S : boolFourierCoeff n (shift g) S = cubeChi n S z*boolFourierCoeff n g S := by
    simp_rw [boolFourierCoeff_eq_expect]
    rw [←expect_comp_cubeMul (fun x => shift g x*cubeChi n S x) z]
    simp only [shift,cubeMul_cubeMul_self,cubeChi_cubeMul]; rw [mul_expect]; apply expect_congr rfl
    intro x _; ring
  have pc S : boolFourierCoeff n P S = if cubeChi n S z=a then boolFourierCoeff n f S else 0 := by
    have funEq : P = fun x => (1/2:ℝ)*(f x+a*shift f x) := by funext x; dsimp [P]; ring
    rw [funEq,boolFourierCoeff_const_mul,boolFourierCoeff_add,boolFourierCoeff_const_mul,shifted]
    rcases ha with rfl|rfl <;> rcases cubeChi_eq_one_or_neg_one S z with e|e <;>
      norm_num [e] <;> ring
  have errorEq (g h : BoolCube n → ℝ) :
      err g h = ∑ S, (boolFourierCoeff n g S-boolFourierCoeff n h S)^2 := by
    dsimp only [err]; rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [boolFourierCoeff_sub]
  have zero (g h : BoolCube n → ℝ) : err g h=0 ↔ g=h := by
    dsimp only [err]; rw [expect_eq_sum_div_two_pow,div_eq_zero_iff]
    simp only [pow_ne_zero _ (two_ne_zero : (2:ℝ)≠0),or_false]
    rw [sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg _]; simp [funext_iff,sub_eq_zero]
  have symm g : (∀ x,shift g x=a*g x) ↔ ∀ S∈B,boolFourierCoeff n g S=0 := by
    constructor
    · intro h S hs; have eq := shifted g S; rw [funext h,boolFourierCoeff_const_mul] at eq
      have hne := (mem_filter.mp hs).2
      exact (mul_eq_zero.mp (show (cubeChi n S z-a)*boolFourierCoeff n g S=0 by
        linarith only [eq])).resolve_left (sub_ne_zero.mpr hne)
    · intro h; apply congrFun (boolFourierCoeff_injective (a₁ := shift g) (a₂ := fun x => a*g x) ?_)
      funext S; rw [shifted,boolFourierCoeff_const_mul]; by_cases e : cubeChi n S z=a
      · rw [e]
      · rw [h S (mem_filter.mpr ⟨mem_univ _,e⟩)]; ring
  refine ⟨(symm P).mpr (fun S hs => by rw [pc,ite_eq_right (mem_filter.mp hs).2]), ?_, ?_, symm f⟩
  · rw [errorEq,sum_filter]; apply sum_congr rfl; intro S _; rw [pc]; split_ifs <;> simp_all
  · intro g hg; have identity : err f g=err f P+err P g := by
      simp_rw [errorEq]; rw [←sum_add_distrib]; apply sum_congr rfl; intro S _; rw [pc]
      by_cases eq : cubeChi n S z=a
      · simp [eq]
      · simp [eq,(symm g).mp hg S (mem_filter.mpr ⟨mem_univ _,eq⟩)]
    refine ⟨identity,?_⟩; rw [identity,add_eq_left,zero,eq_comm]

end BooleanCube
