/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

private lemma triangleEq {I : Type*} (s : Finset I) (v : I → ℝ) :
    |∑ i∈s,v i|=∑ i∈s,|v i| ↔ (∀ i∈s,0≤v i) ∨ (∀ i∈s,v i≤0) := by
  constructor
  · intro eq; by_cases p : 0≤∑ i∈s,v i
    · left; rw [abs_of_nonneg p] at eq
      have z : ∑ i∈s,(|v i|-v i)=0 := by rw [sum_sub_distrib,eq,sub_self]
      intro i hi
      have h := (sum_eq_zero_iff_of_nonneg fun i _ => sub_nonneg.mpr (le_abs_self (v i))).mp z i hi
      linarith [abs_nonneg (v i)]
    · right; rw [abs_of_nonpos (le_of_not_ge p)] at eq
      have z : ∑ i∈s,(|v i|+v i)=0 := by rw [sum_add_distrib,← eq]; ring
      intro i hi
      have h := (sum_eq_zero_iff_of_nonneg fun i _ => by linarith [neg_le_abs (v i)]).mp z i hi
      linarith [abs_nonneg (v i)]
  · rintro (p|p)
    · rw [abs_of_nonneg (sum_nonneg p)]
      exact sum_congr rfl fun i hi => (abs_of_nonneg (p i hi)).symm
    · rw [abs_of_nonpos (sum_nonpos p),← sum_neg_distrib]
      exact sum_congr rfl fun i hi => (abs_of_nonpos (p i hi)).symm

/-- **An affine parity substitution adds the signed Fourier coefficients on each frequency fiber.**
Each output coordinate is the product of a fixed sign and the input signs on its mask.
An output frequency maps to the symmetric difference of its masks; repeated coordinates
cancel in pairs. The pullback coefficient is a signed sum over all frequencies mapping
to the chosen input frequency. Its spectral one-norm equals the original one exactly
when every fiber has sign-consistent contributions, with zeros permitted.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.1, pp. 85–86, which asks how the Fourier transform changes
under linear and affine inputs and under a noninvertible input map. The rectangular
sign-coordinate formula, including its frequency-fiber sum and criterion for exact preservation
of the spectral one-norm, is proved here. -/
theorem affine_walsh_frequency_fibers {m n : ℕ} (mask : Fin n → Finset (Fin m))
    (b : BoolCube n) (f : BoolCube n → ℝ) :
    let Y := fun (x : BoolCube m) j => decide (cubeVal (b j)*cubeChi m (mask j) x=1)
    let F := fun S : Finset (Fin n) => univ.filter fun i => Odd ((S.filter fun j => i∈mask j).card)
    let v := fun S => cubeChi n S b*boolFourierCoeff n f S
    let fiber := fun T => univ.filter fun S => F S=T
    (∀ T, boolFourierCoeff m (f ∘ Y) T=∑ S∈fiber T,v S) ∧
      (∑ T,|boolFourierCoeff m (f ∘ Y) T|)≤∑ S,|boolFourierCoeff n f S| ∧
      ((∑ T,|boolFourierCoeff m (f ∘ Y) T|)=∑ S,|boolFourierCoeff n f S| ↔
        ∀ T,(∀ S∈fiber T,0≤v S) ∨ (∀ S∈fiber T,v S≤0)) := by
  classical
  intro Y F v fiber
  have sign x j : cubeVal (Y x j)=cubeVal (b j)*cubeChi m (mask j) x := by
    rcases cubeChi_eq_one_or_neg_one (mask j) x with h|h <;> cases e : b j <;>
      norm_num [Y,e,h,cubeVal]
  have char S x : cubeChi n S (Y x)=cubeChi n S b*cubeChi m (F S) x := by
    dsimp only [cubeChi]; simp_rw [sign,prod_mul_distrib]; congr 1
    have blocks j : cubeChi m (mask j) x=∏ i,if i∈mask j then cubeVal (x i) else 1 := by
      simp [cubeChi,prod_ite_mem]
    simp_rw [blocks]; rw [prod_comm]; dsimp only [F]; rw [prod_filter]
    apply prod_congr rfl; intro i _; rw [← prod_filter,prod_const]
    cases h : x i <;> by_cases o : Odd ((S.filter fun j => i∈mask j).card) <;>
      simp [cubeVal,o,Odd.neg_one_pow, Nat.not_odd_iff_even.mp] at *
  let a T := ∑ S∈fiber T,v S
  have rep (x : BoolCube m) : (f ∘ Y) x=∑ T,a T*cubeChi m T x := by
    rw [Function.comp_apply,← sum_boolFourierCoeff_mul_cubeChi f (Y x)]; dsimp only [a,fiber]
    simp_rw [sum_mul,sum_filter]; rw [sum_comm]; apply sum_congr rfl; intro S _
    simp [v,char,mul_left_comm,mul_comm]
  have cf T : boolFourierCoeff m (f ∘ Y) T=a T := by
    rw [funext rep,boolFourierCoeff_sum_mul_cubeChi]
  have part : (∑ T,∑ S∈fiber T,|v S|)=∑ S,|boolFourierCoeff n f S| := by
    dsimp only [fiber]; simp_rw [sum_filter]; rw [sum_comm]; simp [v,abs_mul,cubeChi,abs_prod]
  have d T : 0≤(∑ S∈fiber T,|v S|)-|a T| := sub_nonneg.mpr (abs_sum_le_sum_abs ..)
  have diff : (∑ T,((∑ S∈fiber T,|v S|)-|a T|))=(∑ S,|boolFourierCoeff n f S|)-∑ T,|a T| := by
    rw [sum_sub_distrib,part]
  refine ⟨cf,?_,?_⟩
  · simp_rw [cf]; exact sub_nonneg.mp (diff ▸ sum_nonneg (fun T _ => d T))
  · simp_rw [cf]; rw [eq_comm,← sub_eq_zero,← diff,sum_eq_zero_iff_of_nonneg (fun T _ => d T)]
    simp only [mem_univ,true_implies,sub_eq_zero]
    constructor
    · intro h T; exact (triangleEq _ _).mp (h T).symm
    · intro h T; exact ((triangleEq _ _).mpr (h T)).symm

end BooleanCube
