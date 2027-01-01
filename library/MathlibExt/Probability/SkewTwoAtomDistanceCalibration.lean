/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Calibration by ordered two-atom overlap probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, statistical difference, p. 169. Vadhan defines statistical difference on
finite laws. The inverse from a family of skew two-point references is derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.SkewTwoAtomDistanceCalibration
open Finset

/-- **Overlap with a skew reference supported on an ordered pair.** For distinct
labels having masses $x,y$, a reference with masses $a,1-a$ there has overlap equal to
the sum of these two clipped masses. For normalized laws, one minus this overlap is the
statistical distance, so no other coordinates are measured separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, statistical difference, p. 169. Vadhan defines finite statistical
distance. The two-atom calibration readout is defined here. -/
def overlap (a x y : ℝ) := min x a+min y (1-a)

/-- **Ordered pair distances determine the law and distinguish visible minority weights.**
Suppose both laws on a finite set are nonnegative and normalized, both minority weights lie
strictly between zero and one half, and the same designated anchor has mass no larger than the
minority weight in either model. Give three distinct names. Agreement of off-diagonal readings
forces equality of the laws. The weights agree as well unless all common masses are at or
below both minority caps, in which case both caps give the same readings. In the identifiable
case there may be a sole heavy atom above the majority cap; normalization fixes its mass.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, statistical difference, p. 169. Vadhan uses event probabilities to
compare distributions. Ordered skew-reference identification and the complete invisible-weight
exception are proved here. -/
theorem fibers {I : Type*} [Fintype I] (p q : I → ℝ) (a b : ℝ) (o j k : I)
    (oj : o ≠ j) (ok : o ≠ k) (jk : j ≠ k) (ha : 0 < a ∧ a < 1 / 2) (hb : 0 < b ∧ b < 1 / 2)
    (np : ∀ i, 0 ≤ p i) (nq : ∀ i, 0 ≤ q i) (sp : ∑ i, p i = 1) (sq : ∑ i, q i = 1)
    (light : p o ≤ a ∧ q o ≤ b) :
    (∀ i l,i≠l → overlap a (p i) (p l)=overlap b (q i) (q l)) ↔
      p=q ∧ (a=b ∨ ∀ i,p i≤a ∧ p i≤b) := by
  classical
  have third (x y : I) : ∃ t,t≠x ∧ t≠y := by
    by_cases h : o=x ∨ o=y <;> by_cases v : j=x ∨ j=y <;>
      first | exact ⟨o,by tauto⟩ | exact ⟨j,by tauto⟩ | exact ⟨k,by grind⟩
  constructor
  · intro H
    have line i l (ne : i≠l) : min (p i) a+min (p l) (1-a)=min (q i) b+min (q l) (1-b) := H i l ne
    have shift i : min (p i) a-min (q i) b=p o-q o := by
      obtain ⟨l,li,lo⟩ := third i o; have u := line i l li.symm; have v := line o l lo.symm
      rw [min_eq_left light.1,min_eq_left light.2] at v; linarith only [u,v]
    have eqo : p o=q o := by
      have u := line j o oj.symm; have v := shift j
      rw [min_eq_left (show p o ≤ 1-a by linarith [light.1,ha.2]),
        min_eq_left (show q o ≤ 1-b by linarith [light.2,hb.2])] at u
      linarith only [u,v]
    have low i : min (p i) a=min (q i) b := by have h := shift i; linarith only [h,eqo]
    have high i : min (p i) (1-a)=min (q i) (1-b) := by
      obtain ⟨t,ti,_⟩ := third i i; linarith only [line t i ti,low t]
    by_cases visible : ∃ i,min (p i) a<min (p i) (1-a)
    · obtain ⟨i,hi⟩ := visible; have hq := hi; rw [low,high] at hq
      have h₁ : a≤p i := by
        by_contra! h; rw [min_eq_left h.le] at hi; exact (min_le_left ..).not_gt hi
      have h₂ : b≤q i := by
        by_contra! h; rw [min_eq_left h.le] at hq; exact (min_le_left ..).not_gt hq
      have ab := low i; rw [min_eq_right h₁,min_eq_right h₂] at ab; subst b; refine ⟨?_,Or.inl rfl⟩
      funext s; by_contra diff
      have caps : 1-a≤p s ∧ 1-a≤q s := by
        have h := high s; rcases le_total (p s) (1-a) with v|v <;>
          rcases le_total (q s) (1-a) with w|w <;> simp_all [min_def]
      have small (x : I → ℝ) (nx : ∀ i, 0 ≤ x i) (total : ∑ i, x i = 1) (big : 1-a≤x s)
          l (ls : l≠s) : x l ≤ 1-a := by
        have le := sum_le_sum_of_subset_of_nonneg (f := x) (subset_univ ({l,s} : Finset I))
          (fun i _ _ ↦ nx i)
        rw [sum_pair ls,total] at le; linarith [ha.2]
      have eq l (ls : l≠s) : p l=q l := by
        simpa only [min_eq_left (small p np sp caps.1 l ls),min_eq_left (small q nq sq caps.2 l ls)]
          using high l
      have A := sum_erase_add univ p (mem_univ s); have B := sum_erase_add univ q (mem_univ s)
      have C := sum_congr (s₁ := univ.erase s) rfl (fun l h ↦ eq l (mem_erase.mp h).1)
      exact diff (by linarith only [A,B,C,sp,sq])
    · push Not at visible
      have limits i : p i≤a ∧ q i≤b := by
        have v := visible i; have w := v; rw [high,low] at w
        constructor <;> by_contra! h
        · rw [min_eq_right h.le] at v; exact (lt_min h (by linarith [ha.2])).not_ge v
        · rw [min_eq_right h.le] at w; exact (lt_min h (by linarith [hb.2])).not_ge w
      have eq : p=q := funext fun i ↦ by
        simpa only [min_eq_left (limits i).1,min_eq_left (limits i).2] using low i
      exact ⟨eq,Or.inr (fun i ↦ ⟨(limits i).1,eq ▸ (limits i).2⟩)⟩
  · rintro ⟨rfl,rfl|h⟩ i l _; · rfl
    simp only [overlap,min_eq_left (h i).1,min_eq_left (h i).2,
      min_eq_left (show p l ≤ 1-a by linarith [(h l).1,ha.2]),
      min_eq_left (show p l ≤ 1-b by linarith [(h l).2,hb.2])]

end MathlibExt.Probability.SkewTwoAtomDistanceCalibration
