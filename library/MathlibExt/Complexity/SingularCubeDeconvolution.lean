/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Singular cube deconvolution has an exact least-squares residual and a canonical input.**
In fitting $h*u$ to a real target $f$, the unavoidable squared error is the target energy
on frequencies where the kernel coefficient vanishes. On the other frequencies every
minimizer divides the target coefficient by the kernel coefficient. Setting the free
coefficients to zero selects the unique minimum-energy minimizer.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the coefficient product rule for convolution.
Least-squares recovery with a possibly singular kernel, the exact residual and the unique
minimum-energy choice among all least-squares inputs are proved here. -/
theorem singular_cube_deconvolution {n : ℕ} (h f : BoolCube n → ℝ) :
    let k := boolFourierCoeff n h
    let c := boolFourierCoeff n f
    let loss := fun u : BoolCube n → ℝ => 𝔼 x,(boolConv h u x-f x)^2
    let E := fun u : BoolCube n → ℝ => 𝔼 x,u x^2
    let M := ∑ S : Finset (Fin n) with k S=0,c S^2
    ∃ u : BoolCube n → ℝ,(∀ S,boolFourierCoeff n u S=c S/k S) ∧ loss u=M ∧
      (∀ g,M ≤ loss g ∧ (loss g=M ↔ ∀ S,k S≠0 → boolFourierCoeff n g S=c S/k S)) ∧
      ∀ g,loss g=M → E u ≤ E g ∧ (E u=E g ↔ u=g) := by
  classical
  intro k c loss E M
  let u := fun x => ∑ S,c S/k S*cubeChi n S x
  have cf S : boolFourierCoeff n u S=c S/k S := boolFourierCoeff_sum_mul_cubeChi ..
  let d := fun (g : BoolCube n → ℝ) S => if k S=0 then 0 else (k S*boolFourierCoeff n g S-c S)^2
  have nn g S : 0 ≤ d g S := by dsimp [d]; split_ifs <;> positivity
  have gap g : loss g-M=∑ S,d g S := by
    dsimp only [loss,M]; rw [expect_sq_eq_sum_boolFourierCoeff_sq,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro S _; rw [boolFourierCoeff_sub,boolFourierCoeff_boolConv]; change (k S*_-c S)^2-_=d g S
    by_cases z : k S=0 <;> simp [z,d]
  have opt g : loss g=M ↔ ∀ S,k S≠0 → boolFourierCoeff n g S=c S/k S := by
    rw [←sub_eq_zero, gap,sum_eq_zero_iff_of_nonneg (fun S _ => nn g S)]; constructor
    · intro zero S nz; have e := zero S (mem_univ _); simp only [d,ite_eq_right nz] at e
      exact (eq_div_iff nz).mpr (by rw [mul_comm]; exact sub_eq_zero.mp (sq_eq_zero_iff.mp e))
    · intro h S _; by_cases z : k S=0
      · simp [d,z]
      · dsimp only [d]; rw [ite_eq_right z,h S z]; field_simp; ring
  have bound g : M ≤ loss g := by
    linarith only [gap g,sum_nonneg (s := univ) (fun S _ => nn g S)]
  refine ⟨u,cf,(opt u).mpr (fun S _ => cf S),fun g => ⟨bound g,opt g⟩,?_⟩
  intro g best; have matchC := (opt g).mp best
  have le S : boolFourierCoeff n u S^2 ≤ boolFourierCoeff n g S^2 := by
    rw [cf]; by_cases z : k S=0
    · simp [z,sq_nonneg]
    · rw [matchC S z]
  dsimp only [E]; simp_rw [expect_sq_eq_sum_boolFourierCoeff_sq]
  refine ⟨sum_le_sum (fun S _ => le S),⟨?_,fun eq => by rw [eq]⟩⟩
  intro eq; apply boolFourierCoeff_injective; funext S; rw [cf]; by_cases z : k S=0
  · have v := (sum_eq_sum_iff_of_le (fun S (_ : S∈univ) => le S)).mp eq S (mem_univ _)
    simp only [cf,z,div_zero,zero_pow (by decide : 2≠0)] at v ⊢
    exact (sq_eq_zero_iff.mp v.symm).symm
  · exact (matchC S z).symm

end BooleanCube
