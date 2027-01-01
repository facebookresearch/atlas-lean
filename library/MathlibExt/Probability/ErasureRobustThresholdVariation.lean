/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Three candidate threshold cuts with one erasure

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference using events. The
adversarial threshold loss and sharp four-extrema formula are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ErasureRobustThresholdVariation

/-- **Statistical distance on the three bins left by two threshold cuts.** If
$x,y$ are the signed prefix masses for a pair of laws at the two positions, the
three signed bin masses in position order are $x,y-x,-y$ or, if the second cut
comes first, $y,x-y,-x$.
Half their absolute sum is unchanged by interchanging the two cuts.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan defines statistical difference for finite distributions.
This two-cut distance in signed prefix coordinates is defined here. -/
noncomputable def two (x y : ℝ) := (|x|+|y-x|+|y|)/2

/-- **Four prefix extrema determine the best three-cut design under a single erasure.**
There are at least two positive and two negative available cuts. Name two distinct
highest cutpoints and two distinct lowest, allowing ties. After selecting three
different cuts, lose whichever one gives the smallest residual statistical distance.
The maximum is attained either at the two highest and the lowest, or at the two
lowest and the highest. The formula uses the heights, not the temporal ordering;
list each candidate trio in increasing height order solely for enumeration.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169. Vadhan treats distinguishing an output law by events. The
adversarial threshold erasure and the exact robust value from the two highest and two lowest cuts
are derived here. -/
theorem best {I : Type*} (x : I → ℝ) (u v a b : I) (sep : u ≠ v ∧ a ≠ b)
    (sign : 0 < x v ∧ x b < 0) (outer : ∀ i, x a ≤ x i ∧ x i ≤ x u)
    (inner : (∀ i, i ≠ u → x i ≤ x v) ∧ ∀ i, i ≠ a → x b ≤ x i) :
    let keep := fun i j k ↦ min (two (x i) (x j)) (min (two (x i) (x k)) (two (x j) (x k)))
    let high := min (x u) (x v-x a); let low := min (-x a) (x u-x b)
    IsGreatest {z : ℝ | ∃ i j k,i≠j ∧ j≠k ∧ i≠k ∧ x i≤x j ∧ x j≤x k ∧ z=keep i j k}
      (max high low) := by
  intro keep high low
  have form s t (o : s≤t) : two s t=max 0 t-min 0 s := by
    dsimp only [two]; rw [abs_of_nonneg (sub_nonneg.mpr o)]; rw [abs_eq_max_neg,abs_eq_max_neg]
    grind
  have sorted i j k (h : x i≤x j) (l : x j≤x k) : keep i j k=
      min (max 0 (x j)-min 0 (x i)) (max 0 (x k)-min 0 (x j)) := by
    dsimp only [keep]; rw [form _ _ h,form _ _ (h.trans l),form _ _ l]; grind
  have vu := (outer v).2; have ab := (outer b).1
  have av : a≠v := by intro e; rw [e] at ab; linarith [sign.1,sign.2]
  have bu : b≠u := by intro e; rw [←e] at vu; linarith [sign.1,sign.2]
  have au : a≠u := by intro e; rw [e] at ab; linarith [sign.1,sign.2]
  have highFit : keep a v u=high := by
    rw [sorted _ _ _ (outer v).1 vu]; dsimp [high]; grind
  have lowFit : keep a b u=low := by
    rw [sorted _ _ _ ab (outer b).2]; dsimp [low]; grind
  constructor
  · by_cases h : low≤high
    · exact ⟨a,v,u,av,sep.1.symm,au,(outer v).1,vu,(max_eq_left h).trans highFit.symm⟩
    · exact ⟨a,b,u,sep.2,bu,au,ab,(outer b).2,(max_eq_right (le_of_not_ge h)).trans lowFit.symm⟩
  · rintro _ ⟨i,j,k,ij,jk,_,h,l,rfl⟩; rw [sorted _ _ _ h l]
    have p : x j≤x v := by
      by_cases eq : j=u
      · exact l.trans (inner.1 k (by intro e; exact jk (eq.trans e.symm)))
      · exact inner.1 j eq
    have q : x b≤x j := by
      by_cases eq : j=a
      · exact (inner.2 i (by intro e; exact ij (e.trans eq.symm))).trans h
      · exact inner.2 j eq
    have li := (outer i).1; have uk := (outer k).2
    have ap : x a≤0 := ab.trans sign.2.le
    have up : 0≤x u := sign.1.le.trans vu
    by_cases z : 0≤x j
    · apply le_trans _ (le_max_left high low); apply le_min
      · apply (min_le_right _ _).trans
        rw [max_eq_right (z.trans l),min_eq_left z,sub_zero]; exact uk
      · apply (min_le_left _ _).trans; rw [max_eq_right z]
        exact sub_le_sub p (le_min ap li)
    · have neg := le_of_not_ge z
      apply le_trans _ (le_max_right high low); apply le_min
      · apply (min_le_left _ _).trans; rw [max_eq_left neg,min_eq_right (h.trans neg),zero_sub]
        exact neg_le_neg li
      · apply (min_le_right _ _).trans; rw [min_eq_right neg]
        exact sub_le_sub (max_le up uk) q

end MathlibExt.Probability.ErasureRobustThresholdVariation
