/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeConvolution
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset Filter
open scoped BigOperators Topology

/-- **The leading discrepancy of convolution powers counts the extremal frequencies.**
Suppose a real cube score has mean one and largest nonconstant absolute Walsh coefficient
$b>0$. After $k+1$ convolution factors, its mean squared difference from one is the sum of
the nonconstant coefficients to power $2(k+1)$. Dividing by $b^{2(k+1)}$ gives a limit of
one per maximizing frequency. When $b<1$ this is the leading multiplicity in the decay,
including ties between positive and negative coefficients.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Theorem 1.27, p. 30, gives the convolution product formula for Walsh
coefficients. The squared discrepancy after repeated convolution and its asymptotic prefactor
counting extremal frequencies are proved here for mean-one real cube tables with positive
maximal nonconstant coefficient magnitude. -/
theorem convolution_mixing_multiplicity {n : ℕ} (f : BoolCube n → ℝ) (mean : (𝔼 x, f x) = 1)
    (b : ℝ) (pos : 0 < b) (bound : ∀ S : Finset (Fin n), S.Nonempty → |boolFourierCoeff n f S|≤b)
    (att : ∃ S : Finset (Fin n), S.Nonempty ∧ |boolFourierCoeff n f S|=b) :
    let F := fun k => (boolConv f)^[k] f
    let D := fun k => 𝔼 x,(F k x-1)^2
    let A := (univ : Finset (Finset (Fin n))).erase ∅
    let c := boolFourierCoeff n f
    (∀ k : ℕ, D k = ∑ S∈A,c S^(2*(k+1))) ∧
      Tendsto (fun k : ℕ => D k / b^(2*(k+1))) atTop (𝓝 (((A.filter fun S => |c S|=b).card:ℝ))) ∧
      0 < (A.filter fun S => |c S|=b).card := by
  classical
  intro F D A c
  have power k S : boolFourierCoeff n (F k) S=c S^(k+1) := by
    induction k with
    | zero => simp [F,c]
    | succ k ih =>
      dsimp only [F]; rw [Function.iterate_succ_apply',boolFourierCoeff_boolConv]
      change c S*boolFourierCoeff n (F k) S=_; rw [ih,pow_succ]; ring
  have formula k : D k = ∑ S∈A,c S^(2*(k+1)) := by
    dsimp only [D]; rw [expect_sq_eq_sum_boolFourierCoeff_sq,
      ←sum_erase_add _ _ (mem_univ (∅ : Finset (Fin n)))]
    have at0 : c ∅=1 := by simpa [c,expect_eq_boolFourierCoeff_empty] using mean
    simp only [boolFourierCoeff_sub,power,boolFourierCoeff_const,ite_true,at0,one_pow,sub_self,
      zero_pow two_ne_zero,add_zero]
    apply sum_congr rfl; intro S hs
    rw [ite_eq_right (ne_of_mem_erase hs),sub_zero,←pow_mul,Nat.mul_comm]
  let r := fun S => (|c S|/b)^2
  have expand k : D k/b^(2*(k+1)) = ∑ S∈A,(r S)^(k+1) := by
    rw [formula,sum_div]; apply sum_congr rfl; intro S _
    dsimp [r]; simp only [div_pow,sq_abs,pow_mul]
  refine ⟨formula,?_,?_⟩
  · have lim S (hs : S∈A) :
        Tendsto (fun k : ℕ => (r S)^(k+1)) atTop (𝓝 (if |c S|=b then (1:ℝ) else 0)) := by
      by_cases eq : |c S|=b
      · simp [r,eq,pos.ne']
      · rw [ite_eq_right eq]
        have strict : |c S|/b < 1 := (div_lt_one pos).mpr (lt_of_le_of_ne
          (bound S (nonempty_iff_ne_empty.mpr (ne_of_mem_erase hs))) eq)
        have h0 := div_nonneg (abs_nonneg (c S)) pos.le
        have hp : 0 < 1+|c S|/b := by linarith
        have lt : r S < 1 := by dsimp [r]; nlinarith only [mul_pos (sub_pos.mpr strict) hp]
        have lim0 : Tendsto (fun k : ℕ => (r S)^k) atTop (𝓝 0) :=
          tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg _) lt
        simpa only [Function.comp_def,pow_succ,zero_mul] using lim0.mul_const (r S)
    simp_rw [expand]; simpa only [sum_boole] using tendsto_finsetSum A lim
  · obtain ⟨S,ne,h⟩ := att
    exact card_pos.mpr ⟨S, mem_filter.mpr ⟨mem_erase.mpr ⟨ne.ne_empty,mem_univ _⟩,h⟩⟩

end BooleanCube
