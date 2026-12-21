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

/-- **The energy defect from a flat Walsh spectrum equals off-identity autocorrelation energy.**
For a sign table on a cube of size $N$, compare each squared Walsh coefficient to $1/N$.
The sum of the squared errors equals the uniform mean of the squared translation
correlations with the identity contribution removed. Thus flat energy at every frequency
is equivalent to agreement on half the inputs for every nonidentity shift. In even
dimension this is the bentness criterion.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 6.26, p. 151, defines bent sign tables by their Walsh
magnitudes. The exact Parseval identity for deviation from the flat squared spectrum and its
equivalence with zero correlation under every nonidentity translation are proved here; they are
not attributed to the definition. -/
theorem bent_translation_correlation_defect {n : ℕ} (f : BoolCube n → ℝ)
    (sign : ∀ x, f x = 1 ∨ f x = -1) :
    let e : BoolCube n := fun _ => true
    let N := (2:ℝ)^n
    let C := boolConv f f
    let c := boolFourierCoeff n f
    (∑ S, (c S^2-1/N)^2) = (𝔼 z, if z=e then 0 else C z^2) ∧
      ((∀ S, c S^2=1/N) ↔ ∀ z, z≠e → (𝔼 x, if f x = f (cubeMul z x) then (1:ℝ) else 0) = 1/2) := by
  classical
  intro e N C c
  let d := fun x : BoolCube n => if x=e then (1:ℝ) else 0
  have ce : C e=1 := by
    have ex x : cubeMul e x=x := by funext i; simp [cubeMul,e]
    have prod x : f x*f x=1 := by rcases sign x with h|h <;> norm_num [h]
    dsimp only [C,boolConv]; simp_rw [ex,prod]; exact Fintype.expect_const _
  have cd S : boolFourierCoeff n d S=1/N := by
    rw [boolFourierCoeff_eq_sum_div_two_pow]; simp [d,N,e,cubeChi,ite_mul]
  have coeff S : boolFourierCoeff n (fun x => C x-d x) S=c S^2-1/N := by
    rw [boolFourierCoeff_sub,cd]; dsimp [C,c]; rw [boolFourierCoeff_boolConv,sq]
  have off z : (C z-d z)^2=(if z=e then 0 else C z^2) := by by_cases h : z=e <;> simp [d,h,ce]
  have corr z : C z = 2*(𝔼 x, if f x=f (cubeMul z x) then (1:ℝ) else 0)-1 := by
    have ex x : f x*f (cubeMul z x) = 2*(if f x=f (cubeMul z x) then (1:ℝ) else 0)-1 := by
      rcases sign x with h|h <;> rcases sign (cubeMul z x) with k|k <;> norm_num [h,k]
    dsimp only [C,boolConv]; simp_rw [ex,expect_sub_distrib,←mul_expect,Fintype.expect_const]
  have parseval := expect_sq_eq_sum_boolFourierCoeff_sq (fun z => C z-d z)
  simp_rw [coeff,off] at parseval
  refine ⟨parseval.symm,?_⟩
  have equiv : (∀ S, c S^2=1/N) ↔ C=d := by
    constructor
    · intro all; apply boolFourierCoeff_injective; funext S
      dsimp only [C]; rw [boolFourierCoeff_boolConv,cd,←sq]; exact all S
    · intro eq S; have h := coeff S; simp only [eq,sub_self,boolFourierCoeff_zero] at h
      linarith
  rw [equiv]; constructor
  · intro eq z ne; have zero : C z=0 := by rw [eq]; simp [d,ne]
    linarith only [zero,corr z]
  · intro all; funext z; by_cases h : z=e
    · simpa [h,d] using ce
    · have zero : C z=0 := by rw [corr,all z h]; ring
      simpa [d,h] using zero

end BooleanCube
