/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Variation amplification hidden by pooling tilted panels

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite probability laws by
statistical difference. The reverse quantitative control for a shared label reweighting is local.
-/

@[expose] public section

namespace MathlibExt.Probability.PooledTiltMarginalAmplification
open Finset

/-- **The number of distinct label multipliers, not the number of panels, bounds hidden change.**
Two finite joint tables have identical panel totals. Within each panel the second table
reweights the first by the same positive label factors and a positive panel normalizer.
Take any positive change in the pooled label histogram, measured in absolute mass.
The full labelled-panel change divided by this observed change is at most one less than
the number of distinct label factors. No lower mass bound is assumed; the two tables
can have structural zeroes. The bound is unchanged if both masses are normalized to
probabilities, since both variation distances carry the same factor of one half. The
algebraic bound also allows nonpositive label factors and signed reweighted entries.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan compares finite laws through statistical
difference. The quantitative recovery price under within-panel likelihood reweighting is derived
here. -/
theorem price {I J : Type*} [Fintype I] [Fintype J] (P Q : I → J → ℝ)
    (u : I → ℝ) (v : J → ℝ) (non : ∀ i j, 0 ≤ P i j) (norm : ∀ j, 0 < v j)
    (tilt : ∀ i j, Q i j * v j = P i j * u i) (same : ∀ j, (∑ i, Q i j) = ∑ i, P i j) :
    let E := fun i j ↦ Q i j-P i j; let d := fun i ↦ ∑ j,E i j
    let L := ∑ i,|d i|; let K := (univ.image u).card
    0 < L → (∑ i,∑ j,|E i j|)/L ≤ (K:ℝ)-1 := by
  classical
  intro E d L K observed
  let S := univ.image u; let rank := fun x : ℝ ↦ (S.filter (fun y ↦ y<x)).card
  have inS (i) : u i∈S := mem_image_of_mem _ (mem_univ _)
  have below {x y : ℝ} (xy : x<y) (mem : x∈S) : rank x<rank y := by
    apply card_lt_card; apply Finset.ssubset_iff_subset_ne.mpr; constructor
    · exact fun j hj ↦ mem_filter.mpr ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans xy⟩
    · intro eq; have m : x∈S.filter (fun v ↦ v<y) := mem_filter.mpr ⟨mem,xy⟩
      rw [←eq] at m; exact (lt_irrefl x) (mem_filter.mp m).2
  have mono {x y : ℝ} (xy : x≤y) : rank x≤rank y := card_le_card (fun j hj ↦ mem_filter.mpr
      ⟨(mem_filter.mp hj).1,(mem_filter.mp hj).2.trans_le xy⟩)
  have top (i) : rank (u i)<K := card_lt_card (filter_ssubset.mpr ⟨u i,inS _,lt_irrefl _⟩)
  let z := fun j ↦ (rank (v j):ℝ)-1/2
  have charge (i j) : |E i j|≤2*E i j*((rank (u i):ℝ)-z j) := by
    have prod : E i j*v j=P i j*(u i-v j) := by dsimp [E]; linear_combination tilt i j
    rcases lt_trichotomy (u i) (v j) with lt|eq|gt
    · have sg : E i j≤0 := by
        apply nonpos_of_mul_nonpos_left _ (norm j)
        rw [prod]
        exact mul_nonpos_of_nonneg_of_nonpos (non i j) (sub_nonpos.mpr lt.le)
      have gap : (rank (u i):ℝ)+1≤rank (v j) := by exact_mod_cast below lt (inS i)
      rw [abs_of_nonpos sg]
      dsimp [z]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr gap) sg]
    · rw [eq,sub_self,mul_zero] at prod
      have e := (mul_eq_zero.mp prod).resolve_right (norm j).ne'
      simp [e]
    · have sg : 0≤E i j := by
        apply nonneg_of_mul_nonneg_left _ (norm j)
        rw [prod]
        exact mul_nonneg (non i j) (sub_nonneg.mpr gt.le)
      have gap : (rank (v j):ℝ)≤rank (u i) := by exact_mod_cast mono gt.le
      rw [abs_of_nonneg sg]; dsimp [z]; nlinarith only [mul_nonneg (sub_nonneg.mpr gap) sg]
  have col (j) : ∑ i,E i j=0 := by simp [E,sum_sub_distrib,same]
  have mass : ∑ i,d i=0 := by dsimp [d]; rw [sum_comm]; simp only [col,sum_const_zero]
  have center (i) : (2*(rank (u i):ℝ)-((K:ℝ)-1))*d i ≤ ((K:ℝ)-1)*|d i| := by
    have lo : 0≤(rank (u i):ℝ) := by positivity
    have hi : (rank (u i):ℝ)+1≤K := by exact_mod_cast top i
    rcases le_total 0 (d i) with h|h
    · rw [abs_of_nonneg h]; nlinarith only [mul_nonneg (sub_nonneg.mpr hi) h]
    · rw [abs_of_nonpos h]; nlinarith only [mul_nonpos_of_nonneg_of_nonpos lo h]
  apply (div_le_iff₀ observed).2
  calc
    _ ≤ ∑ i,∑ j,2*E i j*((rank (u i):ℝ)-z j) := sum_le_sum (fun i _ ↦ sum_le_sum (fun j _ ↦
        charge i j))
    _ = ∑ i,2*(rank (u i):ℝ)*d i := by
      simp only [mul_sub,sum_sub_distrib]; rw [sum_comm (f:=fun i j ↦ 2*E i j*z j)]
      simp only [←sum_mul,←mul_sum,col,mul_zero,zero_mul,sum_const_zero,sub_zero]
      apply sum_congr rfl; intro i _; dsimp [d]; ring
    _ = ∑ i,(2*(rank (u i):ℝ)-((K:ℝ)-1))*d i := by simp [sub_mul,sum_sub_distrib,←mul_sum,mass]
    _ ≤ _ := by dsimp [L]; rw [mul_sum]; exact sum_le_sum (fun i _ ↦ center i)

end MathlibExt.Probability.PooledTiltMarginalAmplification
