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

/-- **The support size fixes the parity of every integer Walsh numerator.**
For a zero-one table on $n$ bits and every frequency $S$, multiplying its normalized
Walsh coefficient by $2^n$ gives the support size minus twice the number of supported
inputs with negative $S$-character. Thus each numerator is odd exactly when the
support has odd size. In that case every coefficient has magnitude at least $2^{-n}$.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.3, p. 35, which asks for nonvanishing of all Fourier
coefficients of an odd-weight zero-one table on F₂ⁿ for n>1. The parity criterion, its converse,
the dyadic lower bound and the extension to all dimensions are proved here. -/
theorem odd_support_walsh_parity (n : ℕ) (A : Finset (BoolCube n)) (S : Finset (Fin n)) :
    let c := boolFourierCoeff n (fun x => if x∈A then (1:ℝ) else 0) S
    let k := (A.filter (fun x => cubeChi n S x < 0)).card
    let z : ℤ := (A.card:ℤ)-2*k
    (2:ℝ)^n*c=(z:ℝ) ∧ (Odd z ↔ Odd A.card) ∧
      (Odd A.card → 1/(2:ℝ)^n ≤ |c| ∧ c≠0) := by
  classical
  intro c k z
  have tot : (∑ x∈A,cubeChi n S x)=(A.card:ℝ)-2*k := by
    have eq x : cubeChi n S x=1-2*(if cubeChi n S x<0 then 1 else 0 : ℝ) := by
      rcases cubeChi_eq_one_or_neg_one S x with h|h <;> norm_num [h]
    rw [sum_congr rfl (fun x _ => eq x),sum_sub_distrib,← mul_sum,← sum_filter]; simp [k]
  have num : (2:ℝ)^n*c=z := by
    dsimp only [c]; rw [boolFourierCoeff_eq_sum_div_two_pow]; field_simp
    simp_rw [ite_mul,one_mul,zero_mul]; rw [← sum_filter]; simpa [z] using tot
  have par : Odd z ↔ Odd A.card := by
    dsimp only [z]; rw [← Int.odd_natCast]; constructor
    · rintro ⟨i,hi⟩; exact ⟨i+k,by omega⟩
    · rintro ⟨i,hi⟩; exact ⟨i-k,by omega⟩
  refine ⟨num,par,?_⟩; intro odd
  have nz : z≠0 := by obtain ⟨i,hi⟩ := par.mpr odd; omega
  have zp := abs_pos.mpr nz
  have ge : (1:ℝ)≤|(z:ℝ)| := by exact_mod_cast (by omega : (1:ℤ)≤|z|)
  rw [← num,abs_mul,abs_of_pos (by positivity : 0<(2:ℝ)^n)] at ge
  have e : 1 ≤ |c| * 2^n := by linarith only [ge]
  have bound := (div_le_iff₀ (by positivity : 0<(2:ℝ)^n)).mpr e
  exact ⟨bound,fun e => nz (by exact_mod_cast (show (z:ℝ)=0 by rw [← num,e,mul_zero]))⟩

end BooleanCube
