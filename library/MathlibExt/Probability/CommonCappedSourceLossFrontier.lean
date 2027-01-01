/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Simultaneous smoothing with a common atom cap

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9, p. 173. Vadhan defines statistical
difference and limits each atom of a weak source. The common repair for two inputs with possibly
unequal caps is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CommonCappedSourceLossFrontier
open Finset
open MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion (tv)

/-- **Distance paid for replacing one finite law by another.**
For normalized nonnegative masses on the same finite alphabet, the unmatched mass is one
minus their coordinatewise overlap. This is their total variation distance. No cap is
imposed in the definition.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9, p. 173. Vadhan defines statistical
distance by the largest event discrepancy. Here it is written in overlap units for the common
repair problem. -/
private lemma tv_eq_overlap {I : Type*} [Fintype I] {p : I → ℝ} (hp : ∑ i, p i = 1)
    (r : I → ℝ) : tv p r = 1 - ∑ i, min (p i) (r i) := by
  have point (i : I) : max (p i - r i) 0 = p i - min (p i) (r i) := by
    rcases le_total (p i) (r i) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  simp only [tv, point, sum_sub_distrib, hp]

/-- **The clipped common mass fixes the tradeoff between two simultaneous repair budgets.**
Take two nonnegative laws of mass one on a finite alphabet and nonnegative atom caps.
Clip each law coordinatewise at the caps. Assume the sum of the coordinatewise maxima
of the clipped profiles exceeds one. Let $d$ be one minus their common mass and let
$A,B$ be their respective masses above that common part. A capped law within budgets
$u,v$ exists exactly when $u\ge d-A$, $v\ge d-B$ and $u+v\ge d$. Every split of $d$
meeting the individual lower bounds is attained with both distances equal to the budgets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2, p. 169; §6.1.2, Definition 6.9, p. 173. Vadhan describes capped weak
sources and distance between finite laws. The simultaneous tradeoff for a single replacement law
is proved here. -/
theorem frontier {I : Type*} [Fintype I] (p q c : I → ℝ)
    (nn : ∀ i, 0 ≤ p i ∧ 0 ≤ q i ∧ 0 ≤ c i) (unit : ∑ i, p i = 1) (unit' : ∑ i, q i = 1) :
    let a := fun i ↦ min (p i) (c i); let b := fun i ↦ min (q i) (c i)
    let m := fun i ↦ min (a i) (b i); let d := 1-∑ i,m i
    let A := ∑ i,(a i-m i); let B := ∑ i,(b i-m i)
    let ok := fun r : I → ℝ ↦ (∀ i,0≤r i ∧ r i≤c i) ∧ (∑ i,r i)=1
    1 < ∑ i,max (a i) (b i) →
      (∀ u v : ℝ,(∃ r,ok r ∧ tv p r≤u ∧ tv q r≤v) ↔ d-A≤u ∧ d-B≤v ∧ d≤u+v) ∧
      ∀ t : ℝ,d-B≤t → t≤A → ∃ r,ok r ∧ tv p r=d-t ∧ tv q r=t := by
  intro a b m d A B ok cover
  have caps i : a i≤c i ∧ b i≤c i := ⟨min_le_right ..,min_le_right ..⟩
  have ma i : m i≤a i := min_le_left ..
  have mb i : m i≤b i := min_le_right ..
  have ad : A≤d := by
    dsimp only [A,d]
    rw [sum_sub_distrib]
    have h := sum_le_sum (s:=univ) (fun i _ ↦ min_le_left (p i) (c i))
    linarith only [h,unit]
  have bd : B≤d := by
    dsimp only [B,d]
    rw [sum_sub_distrib]
    have h := sum_le_sum (s:=univ) (fun i _ ↦ min_le_left (q i) (c i))
    linarith only [h,unit']
  have ab : d<A+B := by
    have each i : max (a i) (b i)=a i+b i-m i := by
      rcases le_total (a i) (b i) with e|e
      · rw [max_eq_right e,show m i=a i from min_eq_left e]; ring
      · rw [max_eq_left e,show m i=b i from min_eq_right e]; ring
    simp only [each,sum_sub_distrib,sum_add_distrib] at cover
    simp only [A,B,d,sum_sub_distrib]
    linarith
  have pa : 0<A := by linarith
  have pb : 0<B := by linarith
  have construct t (lo : d-B≤t) (hi : t≤A) : ∃ r,ok r ∧ tv p r=d-t ∧ tv q r=t := by
    let s := t/A; let z := (d-t)/B
    have hs : s∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) pa.le,(div_le_one pa).mpr hi⟩
    have hz : z∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg (by linarith) pb.le,(div_le_one pb).mpr (by
        linarith)⟩
    let U := fun i ↦ s*(a i-m i); let V := fun i ↦ z*(b i-m i); let r := fun i ↦ m i+U i+V i
    have su : (∑ i,U i)=t := by dsimp only [U]; rw [←mul_sum]; exact div_mul_cancel₀ _ pa.ne'
    have sv : (∑ i,V i)=d-t := by dsimp only [V]; rw [←mul_sum]; exact div_mul_cancel₀ _ pb.ne'
    have cell i : (0≤r i ∧ r i≤c i) ∧ min (p i) (r i)=m i+U i ∧ min (q i) (r i)=m i+V i := by
      have mu := mul_nonneg hs.1 (sub_nonneg.mpr (ma i))
      have mv := mul_nonneg hz.1 (sub_nonneg.mpr (mb i))
      have lu := mul_le_of_le_one_left (sub_nonneg.mpr (ma i)) hs.2
      have lv := mul_le_of_le_one_left (sub_nonneg.mpr (mb i)) hz.2
      have low : 0 ≤ m i := le_min (le_min (nn i).1 (nn i).2.2) (le_min (nn i).2.1 (nn i).2.2)
      have ua : 0 ≤ U i := mu; have va : 0 ≤ V i := mv
      have hr : r i≤c i := by
        rcases le_total (a i) (b i) with e|e
        · have z : U i=0 := by simp [U,show m i=a i from min_eq_left e]
          dsimp only [r]; rw [z,add_zero]; linarith only [lv,(caps i).2]
        · have z : V i=0 := by simp [V,show m i=b i from min_eq_right e]
          dsimp only [r]; rw [z,add_zero]; linarith only [lu,(caps i).1]
      have left : min (p i) (r i)=min (a i) (r i) := by
        dsimp only [a]; rw [min_assoc,min_eq_right hr]
      have right : min (q i) (r i)=min (b i) (r i) := by
        dsimp only [b]; rw [min_assoc,min_eq_right hr]
      rw [left,right]
      refine ⟨⟨by dsimp only [r]; linarith only [low,ua,va], hr⟩,?_⟩
      rcases le_total (a i) (b i) with e|e
      · have z : U i=0 := by simp [U,show m i=a i from min_eq_left e]
        dsimp only [r]; rw [z,add_zero,show m i=a i from min_eq_left e]
        have vv : V i≤b i-m i := lv
        rw [show m i=a i from min_eq_left e] at vv
        rw [min_eq_left (by linarith only [va]),min_eq_right (by linarith only [vv])]
        exact ⟨rfl,rfl⟩
      · have zz : V i=0 := by simp [V,show m i=b i from min_eq_right e]
        dsimp only [r]
        rw [zz,add_zero,add_zero,show m i=b i from min_eq_right e]
        have uu : U i≤a i-m i := lu
        rw [show m i=b i from min_eq_right e] at uu
        rw [min_eq_right (by linarith only [uu]),min_eq_left (by linarith only [ua])]
        exact ⟨rfl,rfl⟩
    refine ⟨r,⟨fun i ↦ (cell i).1,?_⟩,?_,?_⟩
    · simp only [r,sum_add_distrib,su,sv]; dsimp [d]; ring
    · simp only [tv_eq_overlap unit, fun i ↦ (cell i).2.1, sum_add_distrib, su, d]; ring
    · simp only [tv_eq_overlap unit', fun i ↦ (cell i).2.2, sum_add_distrib, sv, d]; ring
  refine ⟨?_,construct⟩; intro u v; constructor
  · rintro ⟨r,⟨cr,sr⟩,lp,lq⟩
    have hp i : min (p i) (r i)≤a i := le_min (min_le_left ..) ((min_le_right ..).trans (cr i).2)
    have hq i : min (q i) (r i)≤b i := le_min (min_le_left ..) ((min_le_right ..).trans (cr i).2)
    have pair i : min (p i) (r i)+min (q i) (r i)≤m i+r i := by
      rcases le_total (a i) (b i) with e|e
      · rw [show m i=a i from min_eq_left e]; exact add_le_add (hp i) (min_le_right ..)
      · rw [show m i=b i from min_eq_right e]; linarith only [min_le_right (p i) (r i),hq i]
    have P := sum_le_sum (s:=univ) (fun i _ ↦ hp i)
    have Q := sum_le_sum (s:=univ) (fun i _ ↦ hq i)
    have both := sum_le_sum (s:=univ) (fun i _ ↦ pair i)
    rw [sum_add_distrib,sum_add_distrib,sr] at both
    rw [tv_eq_overlap unit] at lp
    rw [tv_eq_overlap unit'] at lq
    simp only [A,B,d,sum_sub_distrib]; grind
  · rintro ⟨hu,hv,sum⟩; let t := max (d-u) (d-B)
    have hi : t≤A := max_le (by linarith) (by linarith)
    obtain ⟨r,ok,lp,lq⟩ := construct t (le_max_right ..) hi
    refine ⟨r,ok,?_,?_⟩
    · rw [lp]; linarith only [le_max_left (d-u) (d-B)]
    · rw [lq]; exact max_le (by linarith) hv

end MathlibExt.Probability.CommonCappedSourceLossFrontier
