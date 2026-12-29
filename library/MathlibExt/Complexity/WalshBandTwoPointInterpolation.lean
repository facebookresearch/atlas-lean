/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open scoped BigOperators
open Finset

/-- **Two evaluations determine a least-energy interpolant in a Walsh band.**
Let a band have size $m$ and let $c$ be the sum of its character products at two sites.
If $|c|<m$, prescribed values $u,v$ have a unique least-mean-square band interpolant.
Its energy is $[m(u^2+v^2)-2cuv]/(m^2-c^2)$. Every other feasible table exceeds that
energy by its squared distance to the interpolant.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 5.15(a), p. 135, asks for the one-point normalization and
energy of a band kernel. The two-site minimum-energy interpolation, its exact energy and
uniqueness for nonsingular kernel data are proved here. -/
theorem walsh_band_two_point_interpolation {n : ℕ} (F : Finset (Finset (Fin n)))
    (a b : BoolCube n) (u v : ℝ)
    (sep : |∑ S ∈ F, cubeChi n S a * cubeChi n S b| < (F.card : ℝ)) :
    let m := (F.card : ℝ)
    let c := ∑ S ∈ F, cubeChi n S a*cubeChi n S b
    let fits := fun g : BoolCube n → ℝ => g a=u ∧ g b=v ∧ ∀ S ∉ F, boolFourierCoeff n g S=0
    ∃ f, fits f ∧ (𝔼 x, f x^2)=(m*(u^2+v^2)-2*c*u*v)/(m^2-c^2) ∧
      ∀ g, fits g → (𝔼 x, g x^2)=(𝔼 x, f x^2)+(𝔼 x, (g x-f x)^2) ∧
        ((𝔼 x, g x^2)=(𝔼 x, f x^2) ↔ g=f) := by
  classical
  intro m c fits
  have hs : |c|<m := sep
  have right : 0 < m+c := by linarith only [(abs_lt.mp hs).1]
  have den : m^2-c^2 ≠ 0 := ne_of_gt (by
    nlinarith only [mul_pos (sub_pos.mpr (abs_lt.mp hs).2) right])
  let A := (m*u-c*v)/(m^2-c^2); let B := (m*v-c*u)/(m^2-c^2)
  let C := fun S => if S∈F then A*cubeChi n S a+B*cubeChi n S b else 0
  let f := fun x => ∑ S,C S*cubeChi n S x
  have coeff S : boolFourierCoeff n f S=C S := boolFourierCoeff_sum_mul_cubeChi ..
  have eval (x : BoolCube n) : f x=A*(∑ S∈F,cubeChi n S a*cubeChi n S x)+
      B*(∑ S∈F,cubeChi n S b*cubeChi n S x) := by
    dsimp only [f,C]; simp_rw [ite_mul,zero_mul,add_mul,mul_assoc]; simp [sum_add_distrib,mul_sum]
  have diag (x : BoolCube n) : (∑ S∈F,cubeChi n S x*cubeChi n S x)=m := by simp [m]
  have sym : (∑ S∈F,cubeChi n S b*cubeChi n S a)=c := by simp only [c,mul_comm]
  have matchF : fits f := by
    refine ⟨?_,?_,?_⟩
    · rw [eval,diag,sym]; dsimp [A,B]; field_simp [den]; ring
    · rw [eval,diag]; change A*c+B*m=v; dsimp [A,B]; field_simp [den]; ring
    · intro S h; rw [coeff]; simp [C,h]
  have innerF (g : BoolCube n → ℝ) (fit : fits g) : (𝔼 x, f x*g x)=A*u+B*v := by
    have rep z : (∑ S∈F,cubeChi n S z*boolFourierCoeff n g S)=g z := by
      rw [←sum_boolFourierCoeff_mul_cubeChi g z,←sum_subset (subset_univ F)
        (fun S _ hs => by rw [fit.2.2 S hs,zero_mul])]; apply sum_congr rfl; intro S _; ring
    rw [expect_mul_eq_sum_boolFourierCoeff_mul]
    simp_rw [coeff,C,ite_mul,zero_mul,add_mul,mul_assoc]
    simp [sum_add_distrib,←mul_sum,rep,fit.1,fit.2.1]
  have ef : (𝔼 x, f x^2)=A*u+B*v := by simpa only [sq] using innerF f matchF
  refine ⟨f,matchF,?_,?_⟩
  · rw [ef]; dsimp [A,B]; field_simp [den]; ring
  · intro g hg
    have e x : (g x-f x)^2=g x^2+f x^2-2*(f x*g x) := by ring
    have diff : (𝔼 x,(g x-f x)^2)=(𝔼 x,g x^2)-(𝔼 x,f x^2) := by
      simp_rw [e,expect_sub_distrib,expect_add_distrib,←mul_expect,innerF g hg,ef]; ring
    refine ⟨by linarith only [diff],?_⟩
    constructor
    · intro eq; have zero : (𝔼 x,(g x-f x)^2)=0 := by linarith only [eq,diff]
      rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at zero
      have all := (sum_eq_zero_iff_of_nonneg fun x _ => sq_nonneg (g x-f x)).mp
        (zero.resolve_right (pow_ne_zero _ (by norm_num)))
      funext x; exact sub_eq_zero.mp (sq_eq_zero_iff.mp (all x (mem_univ _)))
    · rintro rfl; rfl

end BooleanCube
