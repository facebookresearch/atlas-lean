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

/-- **The squared width of a cube translation orbit is its omitted Walsh energy.**
Choose a band containing the largest squared coefficients. Its projection gives the same
squared error on every translate. Any orthonormal family of the same size, with arbitrary
translate-dependent reconstruction coefficients, incurs at least this much error on
average and hence on at least one translate.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 3.24, p. 77, introduces translations of cube functions and
the subsequent passage describes their effect on Walsh coefficients. The exact common-subspace
approximation width of a full translation orbit and the matching mean-square lower bound for
arbitrary orthonormal features are proved here. -/
theorem cube_translation_orbit_width {n : ℕ} (f : BoolCube n → ℝ) (B : Finset (Finset (Fin n)))
    (t : ℝ) (high : ∀ S ∈ B, t ≤ boolFourierCoeff n f S ^ 2)
    (low : ∀ S, S ∉ B → boolFourierCoeff n f S ^ 2 ≤ t) :
    let c := boolFourierCoeff n f
    let tr := fun z x => f (cubeMul x z)
    let tail := ∑ S∈Bᶜ,c S^2
    let err := fun z (h : BoolCube n → ℝ) => 𝔼 x,(tr z x-h x)^2
    (∀ z,err z (fun x => ∑ S∈B,(c S*cubeChi n S z)*cubeChi n S x)=tail) ∧
      ∀ (h : B → BoolCube n → ℝ) (a : BoolCube n → B → ℝ),
        (∀ i j,(𝔼 x,h i x*h j x)=if i=j then 1 else 0) →
        let loss := fun z => err z (fun x => ∑ i,a z i*h i x)
        tail ≤ (𝔼 z,loss z) ∧ ∃ z,tail≤loss z := by
  classical
  intro c tr tail err
  have co z S : boolFourierCoeff n (tr z) S=c S*cubeChi n S z := by
    rw [boolFourierCoeff_eq_expect,←expect_comp_cubeMul (fun x => tr z x*cubeChi n S x) z]
    dsimp only [tr]; simp_rw [cubeMul_cubeMul_self,cubeChi_cubeMul,←mul_assoc,
      ←expect_mul,←boolFourierCoeff_eq_expect]; rfl
  have sqchi S z : cubeChi n S z^2=1 := by rw [sq,cubeChi_mul_self]
  refine ⟨?_,?_⟩
  · intro z; have band x : (∑ S∈B,c S*cubeChi n S z*cubeChi n S x)=
        ∑ S,(if S∈B then c S*cubeChi n S z else 0)*cubeChi n S x := by simp [ite_mul]
    dsimp only [err,tail]; simp_rw [band,expect_sq_eq_sum_boolFourierCoeff_sq,
      boolFourierCoeff_sub,boolFourierCoeff_sum_mul_cubeChi,co]
    have e S : (c S*cubeChi n S z-(if S∈B then c S*cubeChi n S z else 0))^2=
        if S∈Bᶜ then c S^2 else 0 := by by_cases h : S∈B <;> simp [h,mul_pow,sqchi]
    simp_rw [e]; rw [←sum_filter]; congr 1; ext; simp
  · intro h a orth loss
    let C := fun (g : BoolCube n → ℝ) i => 𝔼 x,g x*h i x
    have dot g (b : B → ℝ) : (𝔼 x,(g x-(∑ i,b i*h i x))^2)=
        (𝔼 x,g x^2)-(∑ i,C g i^2)+(∑ i,(b i-C g i)^2) := by
      have cross : (𝔼 x,g x*(∑ i,b i*h i x))=∑ i,b i*C g i := by
        simp_rw [mul_sum,expect_sum_comm]; apply sum_congr rfl; intro i _
        dsimp only [C]; rw [mul_expect]; apply expect_congr rfl; intro x _; ring
      have norm : (𝔼 x,(∑ i,b i*h i x)^2)=∑ i,b i^2 := by
        have e x : (∑ i,b i*h i x)^2=∑ i,∑ j,(b i*b j)*(h i x*h j x) := by
          simp_rw [sq,sum_mul,mul_sum]; apply sum_congr rfl; intro i _
          apply sum_congr rfl; intro j _; ring
        simp_rw [e,expect_sum_comm,←mul_expect,orth,mul_ite,mul_zero,mul_one]; simp [sq]
      have sub x : (g x-(∑ i,b i*h i x))^2=g x^2+(∑ i,b i*h i x)^2-2*(g x*(∑ i,b i*h i x)) := by
        ring
      simp_rw [sub,expect_sub_distrib,expect_add_distrib,←mul_expect,cross,norm,sub_sq,
        sum_add_distrib,sum_sub_distrib];
      have factor : (∑ i,2*b i*C g i)=2*(∑ i,b i*C g i) := by
        rw [mul_sum]; apply sum_congr rfl; intro i _; ring
      rw [factor]; ring
    let m := fun S => ∑ i,boolFourierCoeff n (h i) S^2
    have cap S : m S ≤ 1 := by
      have q i : C (cubeChi n S) i=boolFourierCoeff n (h i) S := by
        dsimp [C]; simp_rw [mul_comm (cubeChi n S _),←boolFourierCoeff_eq_expect]
      have e := dot (cubeChi n S) (C (cubeChi n S))
      simp only [sub_self,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
        zero_pow,sum_const_zero,add_zero,sqchi,Fintype.expect_const,q] at e
      have z : 0≤(𝔼 x,(cubeChi n S x-(∑ i,C (cubeChi n S) i*h i x))^2) :=
        expect_nonneg fun _ _ => sq_nonneg _
      simp_rw [q] at z; dsimp only [m]; linarith only [e,z]
    have total : (∑ S,m S)=(B.card:ℝ) := by
      dsimp only [m]; rw [sum_comm]; simp_rw [←expect_sq_eq_sum_boolFourierCoeff_sq,sq,orth]; simp
    have weight : (∑ S,c S^2*m S) ≤ ∑ S∈B,c S^2 := by
      have e S : c S^2*m S≤(if S∈B then c S^2 else 0)+t*(m S-(if S∈B then 1 else 0)) := by
        by_cases hb : S∈B
        · simp only [ite_eq_left hb]
          nlinarith only [mul_nonneg (sub_nonneg.mpr (high S hb)) (sub_nonneg.mpr (cap S))]
        · simp only [ite_eq_right hb,sub_zero,zero_add]
          exact mul_le_mul_of_nonneg_right (low S hb) (sum_nonneg fun _ _ => sq_nonneg _)
      have v := sum_le_sum (s := univ) (fun S _ => e S)
      simpa [sum_add_distrib,←mul_sum,sum_sub_distrib,total] using v
    have cor z i : C (tr z) i=∑ S,(c S*boolFourierCoeff n (h i) S)*cubeChi n S z := by
      dsimp only [C]; rw [expect_mul_eq_sum_boolFourierCoeff_mul]; simp_rw [co]
      exact sum_congr rfl (fun S _ => by ring)
    have eng z : (𝔼 x,tr z x^2)=∑ S,c S^2 := by
      rw [expect_sq_eq_sum_boolFourierCoeff_sq]; simp_rw [co,mul_pow,sqchi,mul_one]
    have avg i : (𝔼 z,C (tr z) i^2)=∑ S,c S^2*boolFourierCoeff n (h i) S^2 := by
      simp_rw [cor,expect_sq_eq_sum_boolFourierCoeff_sq,boolFourierCoeff_sum_mul_cubeChi,mul_pow]
    have lower z : (∑ S,c S^2)-(∑ i,C (tr z) i^2) ≤ loss z := by
      dsimp only [loss,err]; rw [dot,eng]
      linarith only [sum_nonneg (s := univ) (fun (i : B) _ => sq_nonneg (a z i-C (tr z) i))]
    have bound := expect_le_expect (s := univ) (fun z _ => lower z)
    rw [expect_sub_distrib,Fintype.expect_const,expect_sum_comm] at bound
    simp_rw [avg] at bound; rw [sum_comm] at bound; simp_rw [←mul_sum] at bound
    have split := sum_add_sum_compl B (fun S => c S^2)
    have le : tail≤𝔼 z,loss z := by dsimp only [tail]; linarith only [split,weight,bound]
    refine ⟨le,?_⟩
    obtain ⟨z,_,v⟩ := exists_max_image univ loss univ_nonempty
    exact ⟨z,le.trans (expect_le univ_nonempty (fun x hx => v x hx))⟩

end BooleanCube
