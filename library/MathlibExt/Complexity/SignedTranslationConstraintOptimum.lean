/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import MathlibExt.Analysis.Fourier.BooleanCubeBLR
import Mathlib.Tactic

@[expose] public section
namespace BooleanCube
open Finset
open scoped BigOperators

/-- **A single parity minimizes any weighted collection of signed cube translation tests.**
A shift has a nonnegative test weight and a desired relative sign. For a sign table, its
weighted failure mass is the average of the parity failure masses under its squared Walsh
coefficients. The smallest parity cost is therefore the global minimum. Equality requires
every occupied frequency to minimize that cost; energy on labels with excess cost at least
$\delta>0$ is bounded by the table's excess cost divided by $\delta$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Fact 3.25, p. 78, describes Walsh coefficients under translation. The
exact optimum for simultaneous weighted preferences to agree or disagree under different shifts,
including the full spectral optimality and gap certificate for every sign table, is proved here. -/
theorem signed_translation_constraint_optimum {n : ℕ} (w : BoolCube n → ℝ) (s : BoolCube n → Bool)
    (weight : ∀ z, 0 ≤ w z) :
    let sign := fun f : BoolCube n → ℝ => ∀ x,f x=1 ∨ f x= -1
    let loss := fun f : BoolCube n → ℝ =>
      ∑ z,w z*(𝔼 x,if f (cubeMul x z)=cubeVal (s z)*f x then (0:ℝ) else 1)
    let d := fun S : Finset (Fin n) => ∑ z,if cubeChi n S z=cubeVal (s z) then 0 else w z
    ∃ T : Finset (Fin n), 0≤d T ∧ IsLeast (Set.range d) (d T) ∧
      IsLeast {v | ∃ f,sign f ∧ loss f=v} (d T) ∧
      (∀ f,sign f → loss f=∑ S,(boolFourierCoeff n f S)^2*d S) ∧
      (∀ f,sign f → (loss f=d T ↔ ∀ S,boolFourierCoeff n f S≠0 → d S=d T)) ∧
      ∀ f,sign f → ∀ δ : ℝ,0<δ →
        δ*(∑ S : Finset (Fin n) with d T+δ≤d S,(boolFourierCoeff n f S)^2)≤loss f-d T := by
  classical
  intro sign loss d
  have signedChi S : sign (cubeChi n S) := fun x => cubeChi_eq_one_or_neg_one S x
  have mass f (hf : sign f) : (∑ S,boolFourierCoeff n f S^2)=1 := by
    rw [←expect_sq_eq_sum_boolFourierCoeff_sq]
    have e x : f x^2=1 := by rcases hf x with h|h <;> norm_num [h]
    simp_rw [e,Fintype.expect_const]
  have shift f z S : boolFourierCoeff n (fun x => f (cubeMul x z)) S=
      boolFourierCoeff n f S*cubeChi n S z := by
    simp_rw [boolFourierCoeff_eq_expect]
    rw [←expect_comp_cubeMul (fun x => f (cubeMul x z)*cubeChi n S x) z]
    simp_rw [cubeMul_cubeMul_self,cubeChi_cubeMul,←mul_assoc,←expect_mul]
  have formula f (hf : sign f) : loss f=∑ S,(boolFourierCoeff n f S)^2*d S := by
    have each z : (𝔼 x,if f (cubeMul x z)=cubeVal (s z)*f x then (0:ℝ) else 1)=
        ∑ S,(boolFourierCoeff n f S)^2*(if cubeChi n S z=cubeVal (s z) then 0 else 1) := by
      have bit x : (if f (cubeMul x z)=cubeVal (s z)*f x then (0:ℝ) else 1)=
          (1-cubeVal (s z)*(f x*f (cubeMul x z)))/2 := by
        rcases hf x with l|l <;> rcases hf (cubeMul x z) with r|r <;> cases h : s z <;>
          norm_num [l,r]
      have parity S : (if cubeChi n S z=cubeVal (s z) then (0:ℝ) else 1)=
          (1-cubeVal (s z)*cubeChi n S z)/2 := by
        rcases signedChi S z with l|l <;> cases s z <;> norm_num [l]
      simp_rw [bit,←expect_div,expect_sub_distrib,Fintype.expect_const,←mul_expect,
        expect_mul_eq_sum_boolFourierCoeff_mul f (fun x => f (cubeMul x z)),shift,parity]
      conv_lhs => rw [←mass f hf]
      rw [mul_sum,←sum_sub_distrib,sum_div]; apply sum_congr rfl; intro S _; ring
    dsimp only [loss,d]; simp_rw [each,mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro S _
    apply sum_congr rfl; intro z _; split_ifs <;> ring
  obtain ⟨T,_,least⟩ := exists_min_image univ d univ_nonempty
  have gap f (hf : sign f) : loss f-d T=∑ S,(boolFourierCoeff n f S)^2*(d S-d T) := by
    rw [formula f hf]; simp_rw [mul_sub,sum_sub_distrib,←sum_mul,mass f hf,one_mul]
  have pos f S : 0≤(boolFourierCoeff n f S)^2*(d S-d T) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (least S (mem_univ _)))
  have att : loss (cubeChi n T)=d T := by
    rw [formula _ (signedChi T)]; simp [boolFourierCoeff_cubeChi,ite_pow,ite_mul]
  refine ⟨T,sum_nonneg (fun z _ => by split_ifs <;> first | rfl | exact weight z),
    ⟨⟨T,rfl⟩,fun _ ⟨S,e⟩ => e ▸ least S (mem_univ _)⟩,
    ⟨⟨_,signedChi T,att⟩,?_⟩,formula,?_,?_⟩
  · rintro _ ⟨f,hf,rfl⟩; apply sub_nonneg.mp; rw [gap f hf]; exact sum_nonneg fun _ _ => pos ..
  · intro f hf; rw [←sub_eq_zero,gap f hf,sum_eq_zero_iff_of_nonneg (fun S _ => pos f S)]
    simp [mul_eq_zero,sub_eq_zero,or_iff_not_imp_left]
  · intro f hf δ _; rw [gap f hf,mul_sum,sum_filter]; apply sum_le_sum; intro S _; split_ifs with h
    · nlinarith only [mul_nonneg (sq_nonneg (boolFourierCoeff n f S))
        (by linarith only [h] : 0≤d S-d T-δ)]
    · exact pos f S

end BooleanCube
