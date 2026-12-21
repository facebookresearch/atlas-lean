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

/-- **Self-convolution fixes precisely the uniform densities on cube subgroups.**
A nonnegative real density of uniform mean one is idempotent under convolution exactly when
it is a positive constant on a subgroup and zero outside. For an idempotent density its
Walsh coefficients are zero or one. Its support consists of the points where all characters
with coefficient one simultaneously equal one.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definitions 1.20 and 1.24 and Theorem 1.27, pp. 29–30, give cube
densities, convolution, and its Fourier product rule. The classification of
convolution-idempotent densities by uniform laws on subgroups is proved here. -/
theorem cube_idempotent_density {n : ℕ} (f : BoolCube n → ℝ) (nn : ∀ x, 0 ≤ f x)
    (mean : (𝔼 x, f x) = 1) :
    let c := boolFourierCoeff n f
    (boolConv f f = f ↔ ∃ H : Finset (BoolCube n), (fun _ => true) ∈ H ∧
      (∀ x∈H, ∀ y∈H, cubeMul x y ∈ H) ∧ ∃ h : ℝ, 0 < h ∧ ∀ x, f x=if x∈H then h else 0) ∧
      (boolConv f f=f → (∀ S, c S=0 ∨ c S=1) ∧
        ∀ x, 0 < f x ↔ ∀ S, c S=1 → cubeChi n S x=1) := by
  classical
  intro c
  let P := fun x => ∀ S,c S=1 → cubeChi n S x=1
  have coeff (eq : boolConv f f=f) S : c S=0 ∨ c S=1 := by
    have h := boolFourierCoeff_boolConv f f S; rw [eq] at h
    exact (mul_eq_zero.mp (show c S*(c S-1)=0 by
      dsimp [c]; linarith only [h])).imp_right sub_eq_zero.mp
  have hpos x (h : 0 < f x) : P x := by
    intro S hs
    have zero : (𝔼 y,f y*(1-cubeChi n S y))=0 := by
      simp_rw [mul_sub,mul_one,expect_sub_distrib,←boolFourierCoeff_eq_expect,mean]
      exact sub_eq_zero.mpr hs.symm
    rw [expect_eq_sum_div_two_pow,div_eq_zero_iff] at zero
    have nonneg y : 0 ≤ f y*(1-cubeChi n S y) := by
      rcases cubeChi_eq_one_or_neg_one S y with e|e <;> rw [e] <;> nlinarith [nn y]
    have z := (sum_eq_zero_iff_of_nonneg fun y _ => nonneg y).mp
      (zero.resolve_right (pow_ne_zero _ (by norm_num))) x (mem_univ _)
    exact (sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left h.ne')).symm
  let e : BoolCube n := fun _ => true
  have unit : P e := by intro S _; simp [cubeChi,e]
  have same (eq : boolConv f f=f) x (hx : P x) : f x=f e := by
    rw [←sum_boolFourierCoeff_mul_cubeChi f x,←sum_boolFourierCoeff_mul_cubeChi f e]
    apply sum_congr rfl; intro S _; change c S*_ = c S*_
    rcases coeff eq S with z|z
    · simp [z]
    · rw [hx S z,unit S z]
  obtain ⟨y,hy⟩ : ∃ y,0 < f y := by
    by_contra! h; have all : f=0 := funext fun z => (h z).antisymm (nn z)
    simp [all] at mean
  have ep eq : 0 < f e := (same eq y (hpos y hy)) ▸ hy
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro eq; let H := univ.filter P
    refine ⟨H,mem_filter.mpr ⟨mem_univ _,unit⟩,?_,f e,ep eq,?_⟩
    · intro x hx y hy; apply mem_filter.mpr; refine ⟨mem_univ _,?_⟩
      intro S hs; rw [cubeChi_cubeMul,(mem_filter.mp hx).2 S hs,(mem_filter.mp hy).2 S hs,one_mul]
    · intro x; split_ifs with hx
      · exact same eq x (mem_filter.mp hx).2
      · exact le_antisymm (le_of_not_gt (fun g => hx (mem_filter.mpr ⟨mem_univ _,hpos x g⟩))) (nn x)
  · rintro ⟨H,_,closed,h,_,form⟩; funext x; dsimp only [boolConv]
    have iden y : f y*f (cubeMul x y)=f y*f x := by
      by_cases hy : y∈H
      · have iff : cubeMul x y∈H ↔ x∈H := ⟨fun p => by simpa using closed _ p y hy,
          fun p => closed x p y hy⟩
        rw [form (cubeMul x y),form x]; simp [iff]
      · simp [form y,hy]
    simp_rw [iden,←expect_mul,mean,one_mul]
  · intro eq; refine ⟨coeff eq,fun x => ⟨hpos x,fun hx => ?_⟩⟩; rw [same eq x hx]; exact ep eq

end BooleanCube
