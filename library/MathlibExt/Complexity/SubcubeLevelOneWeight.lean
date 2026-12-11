/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma product_expect {n : ℕ} (h : Fin n → Bool → ℝ) :
    (𝔼 x : BoolCube n, ∏ i,h i (x i)) = ∏ i, ((h i true+h i false)/2) := by
  rw [expect_eq_sum_div_two_pow, ← Fintype.prod_sum h]; simp [prod_div_distrib]

/-- **Mean and first-level Fourier weight of a subcube indicator.**
Take uniform independent bits and fix prescribed values on a nonempty set of $k$
coordinates. The zero-one indicator of the resulting subcube has mean $2^{-k}$.
Its first-level Fourier weight, the sum of squared correlations with individual signs,
is $k\,2^{-2k}$, independently of the prescribed values.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 5.24, p. 125. -/
theorem subcube_level_one_weight {n : ℕ} (S : Finset (Fin n)) (k : ℕ)
    (codim : S.card = k + 1) (z : BoolCube n) :
    let f := fun x : BoolCube n => if ∀ i∈S, x i=z i then (1:ℝ) else 0
    (𝔼 x, f x) = 1/(2:ℝ)^(k+1) ∧
      (∑ i : Fin n, boolFourierCoeff n f {i}^2) = ((k+1:ℕ):ℝ)/(2:ℝ)^(2*(k+1)) := by
  classical
  intro f
  let b (j : Fin n) (v : Bool) : ℝ := if j∈S ∧ v≠z j then 0 else 1
  have view x : f x=∏ j,b j (x j) := by
    by_cases h : ∀ i∈S,x i=z i
    · have all i : b i (x i)=1 := by dsimp [b]; split_ifs <;> grind
      rw [show f x=1 from ite_eq_left h]; simp only [all,prod_const_one]
    · obtain ⟨j,hj,ne⟩ : ∃ j∈S,x j≠z j := by simpa using h
      rw [prod_eq_zero (mem_univ j) (show b j (x j)=0 by simp [b,hj,ne])]; exact ite_eq_right h
  have loc j : (b j true+b j false)/2=if j∈S then (1/2:ℝ) else 1 := by
    cases hz : z j <;> by_cases h : j∈S <;> norm_num [b,hz,h]
  have mean : (𝔼 x, f x)=1/(2:ℝ)^S.card := by
    simp_rw [view]; rw [product_expect]; simp_rw [loc]; simp
  have coeff i : boolFourierCoeff n f {i} = if i∈S then cubeVal (z i)/(2:ℝ)^S.card else 0 := by
    by_cases mem : i∈S
    · rw [ite_eq_left mem,boolFourierCoeff_eq_expect]
      have same x : f x*cubeChi n {i} x=cubeVal (z i)*f x := by
        by_cases h : ∀ j∈S,x j=z j
        · rw [show f x=1 from ite_eq_left h]; simp [cubeChi,h i mem]
        · rw [show f x=0 from ite_eq_right h]; ring
      simp_rw [same]; rw [← mul_expect,mean]; ring
    · have inv : (fun x => f (flipCoord x i))=f := by
        funext x; have eq : (∀ j∈S,flipCoord x i j=z j) ↔ ∀ j∈S,x j=z j := by
          apply forall₂_congr; intro j hj
          have ne : j≠i := fun h => mem (h ▸ hj)
          rw [flipCoord_apply_of_ne (i := i) x ne]
        simp [f,eq]
      have c := boolFourierCoeff_comp_flipCoord f i {i}; rw [inv] at c
      simp only [mem_singleton_self,ite_true] at c; rw [ite_eq_right mem]; linarith
  rw [← codim]; refine ⟨mean,?_⟩
  have v i : cubeVal (z i)^2=1 := by cases hz : z i <;> norm_num [cubeVal]
  simp_rw [coeff,ite_pow,div_pow,v]; simp [← pow_mul,mul_comm S.card,div_eq_mul_inv]

end BooleanCube
