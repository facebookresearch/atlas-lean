/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Information loss at a hidden walk midpoint

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37. Vadhan uses powers of finite transition
matrices. The two-step score projection and its loss are proved here. The loss is strict for
nonzero row-centered scores under positive transitions and positive starting weights.
-/

@[expose] public section
namespace MathlibExt.Probability.MidpointTransitionScoreLoss
open Finset
variable {I : Type*} [Fintype I]

/-- **Complete score of two steps.** Add the two one-step scores on a fully
observed route. For a differentiable family of positive transition rows, these are
log-likelihood derivatives at a fixed parameter, with starting law held fixed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37. Vadhan uses finite walk transition matrices.
The present observation either records or hides the middle state. -/
def pathScore (s : I → I → ℝ) (i j k : I) := s i j+s j k

/-- **A hidden midpoint does not increase transition-score information, and strictly reduces it
for a nonzero row-centered score.** Assume
strictly positive transition probabilities and starting weights on a nonempty finite
state space. A score has mean zero in each transition row. Replacing the full path
score by its conditional mean given the endpoints costs exactly the weighted squared
residual below. The loss is zero only for the identically zero score. No stationarity
of the starting weights is required; unit total gives the information interpretation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices, pp. 35–37. Vadhan uses products of transition matrices
for walks. The projected score identity is proved here, with its strictness for nonzero
row-centered scores under positive transitions and positive starting weights. -/
theorem loss [Nonempty I] (P s : I → I → ℝ) (w : I → ℝ) (wp : ∀ i, 0 < w i)
    (pp : ∀ i j, 0 < P i j) (row : ∀ i, (∑ j, P i j) = 1)
    (center : ∀ i, (∑ j, P i j * s i j) = 0) :
    let W := fun i j k ↦ P i j*P j k; let m := fun i k ↦ ∑ j,W i j k
    let b := fun i k ↦ (∑ j,W i j k*pathScore s i j k)/m i k
    let full := ∑ i,w i*(∑ k,∑ j,W i j k*(pathScore s i j k)^2)
    let seen := ∑ i,w i*(∑ k,m i k*(b i k)^2)
    full-seen=(∑ i,w i*(∑ k,∑ j,W i j k*(pathScore s i j k-b i k)^2)) ∧
      seen≤full ∧ (seen=full ↔ ∀ i j,s i j=0) := by
  classical
  intro W m b full seen
  have pos i j k : 0<W i j k := mul_pos (pp i j) (pp j k)
  have mp i k : 0<m i k := sum_pos (fun j _ ↦ pos i j k) univ_nonempty
  have cell i k : (∑ j,W i j k*(pathScore s i j k)^2)-m i k*(b i k)^2=
      ∑ j,W i j k*(pathScore s i j k-b i k)^2 := by
    have mean : b i k*m i k=∑ j,W i j k*pathScore s i j k := div_mul_cancel₀ _ (mp i k).ne'
    have exp j : W i j k*(pathScore s i j k-b i k)^2=W i j k*(pathScore s i j k)^2-
        2*b i k*(W i j k*pathScore s i j k)+(b i k)^2*W i j k := by ring
    simp_rw [exp,sum_add_distrib,sum_sub_distrib,← mul_sum]; rw [← mean]; change _=_+_*m i k; ring
  have gap : full-seen=∑ i,w i*(∑ k,∑ j,W i j k*(pathScore s i j k-b i k)^2) := by
    dsimp only [full,seen]; rw [← sum_sub_distrib]; apply sum_congr rfl; intro i _
    rw [← mul_sub,← sum_sub_distrib]; simp_rw [cell]
  have nn i j k : 0≤W i j k*(pathScore s i j k-b i k)^2 := mul_nonneg (pos i j k).le (sq_nonneg _)
  have n i k : 0≤∑ j,W i j k*(pathScore s i j k-b i k)^2 := sum_nonneg fun j _ ↦ nn i j k
  have z i : 0≤w i*(∑ k,∑ j,W i j k*(pathScore s i j k-b i k)^2) :=
    mul_nonneg (wp i).le (sum_nonneg fun k _ ↦ n i k)
  refine ⟨gap,by linarith [sum_nonneg (s := univ) (fun i _ ↦ z i)],?_⟩; constructor
  · intro equal; have e : full-seen=0 := by linarith
    have bridge i j k : pathScore s i j k=b i k := by
      have r := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ z i)).mp (gap.symm.trans e) i (mem_univ _)
      have t := (sum_eq_zero_iff_of_nonneg (fun k _ ↦ n i k)).mp
        ((mul_eq_zero.mp r).resolve_left (wp i).ne') k (mem_univ _)
      have u := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn i j k)).mp t j (mem_univ _)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp u).resolve_left (pos i j k).ne'))
    let o := Classical.arbitrary I; let g := fun i ↦ s i o
    have repr i j : s i j=g i+s o o-g j := by
      have h := (bridge i j o).trans (bridge i o o).symm; dsimp [pathScore] at h
      dsimp [g]; linarith
    have harm i : (∑ j,P i j*g j)=g i+s o o := by
      have e := center i
      simp_rw [repr i,mul_sub,sum_sub_distrib,← sum_mul,row,one_mul] at e; linarith
    obtain ⟨a,_,hi⟩ := exists_max_image univ g univ_nonempty
    obtain ⟨d,_,lo⟩ := exists_min_image univ g univ_nonempty
    have up := sum_le_sum (s := univ) (fun j _ ↦
       mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (pp a j).le)
    have dn := sum_le_sum (s := univ) (fun j _ ↦
       mul_le_mul_of_nonneg_left (lo j (mem_univ _)) (pp d j).le)
    rw [harm,← sum_mul,row,one_mul] at up; rw [harm,← sum_mul,row,one_mul] at dn
    have c : s o o=0 := by linarith
    have con j : g j=g a := by
      by_contra ne; have strict := sum_lt_sum (fun k _ ↦
         mul_le_mul_of_nonneg_left (hi k (mem_univ _)) (pp a k).le)
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hi j (mem_univ _)) ne) (pp a j)⟩
      rw [harm,← sum_mul,row,one_mul,c,add_zero] at strict; exact strict.false
    intro i j; rw [repr,con i,con j,c]; ring
  · intro zero; simp [full,seen,b,pathScore,zero]

end MathlibExt.Probability.MidpointTransitionScoreLoss
