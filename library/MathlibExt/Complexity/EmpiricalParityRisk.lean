/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube

open Finset
open scoped BigOperators

private lemma centered_sums {R : Type*} [Fintype R] [Nonempty R] (Y : R → ℝ)
    (hY : (𝔼 a, Y a) = 0) (m : ℕ) :
    let Z := fun x : Fin m → R => ∑ j, Y (x j)
    (𝔼 x, Z x) = 0 ∧ (𝔼 x, Z x ^ 2) = m * (𝔼 a, Y a ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let Z := fun x : Fin m → R => ∑ j, Y (x j)
    have split (F : (Fin (m + 1) → R) → ℝ) : (𝔼 x, F x) = 𝔼 a, 𝔼 y, F (Fin.cons a y) := by
      rw [← expect_product',univ_product_univ]
      exact (Fintype.expect_equiv (Fin.consEquiv (fun _ => R)) _ F (fun _ => rfl)).symm
    have z0 : (𝔼 x, Z x) = 0 := ih.1
    have z2 : (𝔼 x, Z x ^ 2) = m * (𝔼 a, Y a ^ 2) := ih.2
    have view a (x : Fin m → R) : (∑ j, Y (Fin.cons a x j)) = Y a + Z x := by
      rw [Fin.sum_univ_succ]; rfl
    constructor
    · rw [split]; simp only [view,expect_add_distrib,Fintype.expect_const,z0,add_zero,hY]
    · rw [split]; simp only [view,add_sq,expect_add_distrib,Fintype.expect_const, ← mul_expect,z0,
        mul_zero,add_zero,z2,Nat.cast_succ]; ring

/-- **Exact prediction risk of empirical parity coefficients from one shared sample.**
For a sign-valued response $f$ on $n$ fair bits, draw $m>0$ independent uniform labelled
points. For each parity in a fixed family $U$, average the product of the label and that
parity on the same $m$ points. Predict by the sum of the resulting weighted parities.
Averaged over the sample and an independent uniform test point, squared prediction error
is $1-W+(|U|-W)/m$, where $W$ is the sum of the true squared coefficients on $U$. Thus
the formula includes the error outside the retained family and the cost of estimation.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May
2021 arXiv edition, Theorem 3.29 and Propositions 3.30–3.31, pp. 79–81, especially the displayed
squared-error decomposition on p. 81. The book analyzes parity estimation and decomposes the
population squared error. The exact expected risk with one shared sample, including its
finite-sample coefficient, is proved here. -/
theorem empirical_parity_risk {n m : ℕ} (hm : 0 < m) (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) (U : Finset (Finset (Fin n))) :
    let est := fun (v : Fin m → BoolCube n) S => (𝔼 j, f (v j) * cubeChi n S (v j))
    let g := fun v x => ∑ S ∈ U, est v S * cubeChi n S x
    let W := ∑ S ∈ U, boolFourierCoeff n f S ^ 2
    (𝔼 v : Fin m → BoolCube n, 𝔼 x, (f x - g v x) ^ 2) = 1-W+(U.card-W)/m := by
  classical
  intro est g W
  let a := boolFourierCoeff n f
  have norm : ∑ S,a S^2=1 := by
    rw [← expect_sq_eq_sum_boolFourierCoeff_sq]; have one x : f x^2=1 := by
      rcases sign x with h|h <;> simp [h]
    simp [one]
  have mse S : (𝔼 v : Fin m → BoolCube n,(a S-est v S)^2)=(1-a S^2)/m := by
    let h x := f x*cubeChi n S x
    have mean : (𝔼 x,h x)=a S := (boolFourierCoeff_eq_expect ..).symm
    have one x : h x^2=1 := by
      have z := cubeChi_mul_self n S x
      rcases sign x with u|u <;> simp only [h,u,sq] <;> nlinarith
    let Y x := h x-a S
    have zero : (𝔼 x,Y x)=0 := by simp [Y,expect_sub_distrib,mean]
    have var : (𝔼 x,Y x^2)=1-a S^2 := by
      simp only [Y,sub_sq,one,mul_assoc,expect_add_distrib,expect_sub_distrib, ← mul_expect,
        ← expect_mul,Fintype.expect_const,mean]; ring
    have pos : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
    have avg (v : Fin m → BoolCube n) : a S-est v S = -(∑ j,Y (v j))/m := by
      dsimp only [est]; rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      simp only [Y,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,h]
      field_simp; ring
    simp only [avg,div_pow,even_two.neg_pow, ← expect_div,(centered_sums Y zero m).2,var]
    field_simp
  have coeff v S : boolFourierCoeff n (g v) S=if S∈U then est v S else 0 := by
    have view : g v=fun x => ∑ T,(if T∈U then est v T else 0)*cubeChi n T x := by
      funext x; simp [g,ite_mul]
    rw [view,boolFourierCoeff_sum_mul_cubeChi]
  have loss v : (𝔼 x,(f x-g v x)^2) = (∑ S ∈ U,(a S-est v S)^2)+ (1-W) := by
    rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [boolFourierCoeff_sub,coeff]
    rw [← sum_add_sum_compl U]; rw [← sum_add_sum_compl U] at norm
    simp only [a] at *
    congr 1
    · apply sum_congr rfl; intro S mem; simp [mem]
    · have rest : (∑ S ∈ Uᶜ,(boolFourierCoeff n f S-(if S∈U then est v S else 0))^2) =
          ∑ S ∈ Uᶜ,boolFourierCoeff n f S^2 := by
        apply sum_congr rfl; intro S h; simp [show S∉U from mem_compl.mp h]
      rw [rest]; dsimp only [W]; linarith
  simp only [loss,expect_add_distrib,Fintype.expect_const,expect_sum_comm,mse, ← sum_div,
    sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,W,a]; ring

end BooleanCube
