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
open Finset
open scoped BigOperators

/-- **A four-bit sign rule can have its entire spectrum on pairs and still use every bit.**
The four pair coefficients, in cyclic order $01,12,23,30$, are $1/2,1/2,1/2,-1/2$;
all other coefficients vanish. The resulting polynomial takes only the two signs.
Each coordinate has influence $1/2$, and flipping any single coordinate changes the value at
some input, so no three coordinates determine the output.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.19(c), p. 37, which asks whether Boolean functions whose
Fourier mass is on levels at most two, or on level two alone, must depend on at most two or
three inputs; and Exercise 1.1(m), p. 34 (not read; unverified), which defines the sortedness
function $\mathrm{Sort}_4$, credited to Ambainis in the notes of §1.7 (not read; unverified),
and asks for its Fourier expansion. The function here is $-\mathrm{Sort}_4$, with the
coordinates $1,\dots,4$ renamed $0,\dots,3$. Exercise 2.7, p. 61 (not read; unverified), and
Exercise 2.26, p. 63 (not read; unverified), ask for the first-coordinate influence and the total
influence of $\mathrm{Sort}_4$, which negation does not change; Theorem 2.20, p. 48
(not read; unverified), expresses each influence through the Fourier coefficients, and
Exercise 2.11, p. 62 (not read; unverified), asks to show that every coordinate of a set with a
nonzero coefficient is relevant. -/
theorem four_bit_quadratic_switch :
    let a := fun S : Finset (Fin 4) =>
      ((if S={0,1} then 1 else 0)+(if S={1,2} then 1 else 0)+
        (if S={2,3} then 1 else 0)-(if S={3,0} then 1 else 0) : ℝ)/2
    ∃ f : BoolCube 4 → ℝ, (∀ x, f x=1 ∨ f x= -1) ∧
      (∀ S,boolFourierCoeff 4 f S=a S) ∧ (∀ S, S.card≠2 → boolFourierCoeff 4 f S=0) ∧
      ∀ i : Fin 4, boolInfluence f i=1/2 ∧ ∃ x,f (flipCoord x i)≠f x := by
  classical
  intro a
  let f (x : BoolCube 4) := ∑ S,a S*cubeChi 4 S x
  have coeff (S : Finset (Fin 4)) : boolFourierCoeff 4 f S=a S :=
    boolFourierCoeff_sum_mul_cubeChi a S
  have eval x : f x=(cubeVal (x 0)*cubeVal (x 1)+cubeVal (x 1)*cubeVal (x 2)+
      cubeVal (x 2)*cubeVal (x 3)-cubeVal (x 3)*cubeVal (x 0))/2 := by
    dsimp [f,a]; simp_rw [div_mul_eq_mul_div,← sum_div,sub_mul,add_mul,sum_sub_distrib,
      sum_add_distrib,ite_mul,one_mul,zero_mul,sum_ite_eq']; norm_num [cubeChi]
  have sign x : f x=1 ∨ f x= -1 := by
    rw [eval]; cases h : x 0 <;> cases e : x 1 <;> cases t : x 2 <;>
      cases z : x 3 <;> norm_num [cubeVal]
  refine ⟨f,sign,coeff,?_,?_⟩
  · intro S bad; rw [coeff]; dsimp [a]; split_ifs <;> subst_vars <;> norm_num at *
  · intro i; have infl : boolInfluence f i=1/2 := by
      rw [boolInfluence_eq_sum_sq]; simp_rw [coeff]
      have sqc (S : Finset (Fin 4)) : (a S)^2=((if S={0,1} then 1 else 0)+
          (if S={1,2} then 1 else 0)+(if S={2,3} then 1 else 0)+
          (if S={3,0} then 1 else 0):ℝ)/4 := by
        have ne₁ : ({0,1} : Finset (Fin 4))≠{1,2} := by decide
        have ne₂ : ({0,1} : Finset (Fin 4))≠{2,3} := by decide
        have ne₃ : ({0,1} : Finset (Fin 4))≠{3,0} := by decide
        have ne₄ : ({1,2} : Finset (Fin 4))≠{2,3} := by decide
        have ne₅ : ({1,2} : Finset (Fin 4))≠{3,0} := by decide
        have ne₆ : ({2,3} : Finset (Fin 4))≠{3,0} := by decide
        dsimp only [a]; split_ifs <;> subst_vars <;> first | contradiction | norm_num
      simp_rw [sqc,← sum_div,sum_add_distrib,sum_ite_eq']; fin_cases i <;> norm_num
    refine ⟨infl,?_⟩; by_contra! no
    rw [boolInfluence_eq_expect_ite_ne sign] at infl; simp [no] at infl

end BooleanCube
