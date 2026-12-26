/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Commuting with one interior cube-noise rate is equivalent to preserving Walsh degrees.**
Let $L$ be a real linear map on cube tables and fix $0<r<1$. Then $LT_r=T_rL$ exactly
when the coefficient of $L\chi_S$ at $T$ vanishes whenever $|T|\ne|S|$. This block
condition is equivalent to commutation with every noise multiplier, even at real rates
outside the probabilistic interval.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, gives the Fourier multipliers of cube noise.
The exact block criterion for an arbitrary linear operator to commute with one interior positive
rate, and its equivalence to commuting with every real noise rate, are proved here. -/
theorem cube_noise_commutant {n : ℕ} (L : (BoolCube n → ℝ) →ₗ[ℝ] (BoolCube n → ℝ))
    (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let comm := fun s : ℝ => ∀ f, L (boolNoiseOp s f)=boolNoiseOp s (L f)
    let A := fun S T => boolFourierCoeff n (L (cubeChi n S)) T
    (comm r ↔ ∀ S T : Finset (Fin n), S.card≠T.card → A S T=0) ∧
      (comm r ↔ ∀ s : ℝ, comm s) := by
  classical
  intro comm A
  have expan f : f=∑ S,boolFourierCoeff n f S • cubeChi n S := by
    funext x; rw [Finset.sum_apply]; exact (sum_boolFourierCoeff_mul_cubeChi f x).symm
  have sys f T : boolFourierCoeff n (L f) T=∑ S,boolFourierCoeff n f S*A S T := by
    have image : L f=∑ S,boolFourierCoeff n f S • L (cubeChi n S) := by
      conv_lhs => rw [expan f,map_sum]
      simp only [map_smul]
    have point x : L f x=∑ S,boolFourierCoeff n f S * L (cubeChi n S) x := by
      rw [image,Finset.sum_apply]; rfl
    rw [boolFourierCoeff_eq_sum_div_two_pow]; simp_rw [point]
    simp_rw [sum_mul,mul_assoc]; rw [sum_comm,sum_div]; apply sum_congr rfl; intro S _
    dsimp only [A]; rw [boolFourierCoeff_eq_sum_div_two_pow (L (cubeChi n S)) T,←mul_sum]; ring
  have vanish (eq : comm r) S T (ne : S.card≠T.card) : A S T=0 := by
    have h := congrArg (fun f => boolFourierCoeff n f T) (eq (cubeChi n S))
    rw [boolNoiseOp_cubeChi] at h
    change boolFourierCoeff n (L ((r^S.card) • cubeChi n S)) T=_ at h
    rw [map_smul] at h
    change boolFourierCoeff n (fun x => r^S.card*L (cubeChi n S) x) T=_ at h
    rw [boolFourierCoeff_const_mul,boolFourierCoeff_boolNoiseOp] at h
    have nz : r^S.card≠r^T.card := fun e => ne (pow_right_injective₀ hr.1 hr.2.ne e)
    exact (mul_eq_zero.mp (show (r^S.card-r^T.card)*A S T=0 by
      dsimp [A]; linarith only [h])).resolve_left
      (sub_ne_zero.mpr nz)
  have suff (h : ∀ S T : Finset (Fin n), S.card≠T.card → A S T=0) s : comm s := by
    intro f; apply boolFourierCoeff_injective; funext T
    rw [sys,boolFourierCoeff_boolNoiseOp,sys,mul_sum]; apply sum_congr rfl; intro S _
    rw [boolFourierCoeff_boolNoiseOp]; by_cases e : S.card=T.card
    · rw [e]; ring
    · simp [h S T e]
  exact ⟨⟨vanish,fun h => suff h r⟩,⟨fun h => suff (vanish h),fun h => h r⟩⟩

end BooleanCube
