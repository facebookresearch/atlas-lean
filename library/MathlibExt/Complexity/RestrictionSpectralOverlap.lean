/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset

/-- **Fixing one sign costs the spectral overlap of its two Walsh blocks on average.**
Write a cube score with an extra sign as $g(x)+z h(x)$ and denote the Walsh coefficients
of $g,h$ by $A_S,B_S$. The two restrictions have coefficients $A_S+B_S$ and $A_S-B_S$.
The mean of their spectral one-norms falls short of $\sum_S(|A_S|+|B_S|)$ by exactly
$\sum_S\min(|A_S|,|B_S|)$. Neither restriction loses mass exactly when the supports of
the two blocks are disjoint.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 3.7(a), p. 86, asks whether restriction can increase the
spectral one-norm. The exact expected loss on fixing one sign, and the simultaneous no-loss
condition in terms of disjoint frequency supports, are proved here using the two Walsh blocks. -/
theorem restriction_spectral_overlap {n : ℕ} (g h : BoolCube n → ℝ) :
    let A := boolFourierCoeff n g
    let B := boolFourierCoeff n h
    let norm := fun f : BoolCube n → ℝ => ∑ S, |boolFourierCoeff n f S|
    let plus := norm (fun x => g x+h x)
    let minus := norm (fun x => g x-h x)
    let all := norm g + norm h
    plus ≤ all ∧ minus ≤ all ∧ all-(plus+minus)/2 = ∑ S, min |A S| |B S| ∧
      ((plus=all ∧ minus=all) ↔ ∀ S, A S=0 ∨ B S=0) := by
  classical
  intro A B norm plus minus all
  have bound (e : ℝ) (he : e=1 ∨ e= -1) :
      (∑ S, |A S+e*B S|) ≤ all := by
    dsimp only [all,norm]; rw [←sum_add_distrib]; apply sum_le_sum; intro S _
    calc _ ≤ |A S|+|e*B S| := abs_add_le ..
         _ = _ := by rcases he with rfl|rfl <;> simp [A,B]
  have plusF : plus = ∑ S, |A S+B S| := by
    dsimp only [plus,norm]; simp_rw [boolFourierCoeff_add]; rfl
  have minusF : minus = ∑ S, |A S-B S| := by
    dsimp only [minus,norm]; simp_rw [boolFourierCoeff_sub]; rfl
  have p := bound 1 (Or.inl rfl); have m := bound (-1) (Or.inr rfl)
  simp only [one_mul,←plusF] at p; simp only [neg_one_mul,←sub_eq_add_neg,←minusF] at m
  have diff : all-(plus+minus)/2=∑ S,min |A S| |B S| := by
    rw [plusF,minusF,←sum_add_distrib,sum_div]; dsimp only [all,norm]
    rw [←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl; intro S _; change |A S|+|B S|-(|A S+B S|+|A S-B S|)/2=_
    simp only [abs,max_def,min_def]; split_ifs <;> linarith
  refine ⟨p,m,diff,?_⟩
  have van : (∑ S,min |A S| |B S|)=0 ↔ ∀ S,A S=0 ∨ B S=0 := by
    rw [sum_eq_zero_iff_of_nonneg fun S _ => le_min (abs_nonneg _) (abs_nonneg _)]
    simp only [mem_univ,true_implies]; apply forall_congr'; intro S
    by_cases le : |A S| ≤ |B S|
    · rw [min_eq_left le]; constructor
      · intro e; exact Or.inl (abs_eq_zero.mp e)
      · rintro (e|e)
        · exact abs_eq_zero.mpr e
        · rw [e,abs_zero] at le; exact le.antisymm (abs_nonneg _)
    · rw [min_eq_right (le_of_not_ge le)]; constructor
      · intro e; exact Or.inr (abs_eq_zero.mp e)
      · rintro (e|e)
        · exfalso; exact le (by simp [e])
        · exact abs_eq_zero.mpr e
  rw [←van,←diff]; constructor
  · rintro ⟨a,b⟩; rw [a,b]; ring
  · intro e; constructor <;> linarith

end BooleanCube
