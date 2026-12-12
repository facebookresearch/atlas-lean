/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory
open Set

/-- **When a split repetition report is more reliable than a unanimous one.**
Normally three copies of a binary message pass through independent flips with chance $e$
each, $0<e<1/2$. With probability $h<1$ the entire report is instead filled with the
same fair bit independent of the message. A two-to-one report has conditional majority
accuracy $1-e$. A unanimous report is less accurate exactly when
$h>2(1-h)e(1-e)$. Among randomized acceptance rules depending only on whether the vote
was unanimous, the best one at fixed total acceptance preferentially keeps the more
accurate report type. Given the population split frequency and the conditional majority
accuracy on splits, measured against known true messages, $e$ and $h$ are identifiable,
even on the side of the threshold where unanimity is misleading.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.13, p. 177 (an erasure observation).
Proved here: the shared replacement model, reliability reversal and selective acceptance rule.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem shared_fill_unanimity_reliability (e h : ℝ) (err : e ∈ Ioo 0 (1 / 2))
    (fill : h ∈ Ico 0 1) :
    let S := (1-h)*3*e*(1-e); let U := 1-S
    let C := (1-h)*3*e*(1-e)^2; let D := (1-h)*(1-e)^3+h/2
    let A := C/S; let B := D/U
    0<S ∧ 0<U ∧ A=1-e ∧ (B<A ↔ 2*(1-h)*e*(1-e)<h) ∧
      e=1-A ∧ h=1-S/(3*A*(1-A)) ∧
      ∀ m∈Icc (0:ℝ) 1,let lo := max 0 (m-U); let hi := min S m
        let merit := fun z : ℝ => A*z+B*(m-z)
        (∀ z : ℝ,(∃ s u : ℝ,s∈Icc 0 1 ∧ u∈Icc 0 1 ∧ S*s+U*u=m ∧ z=S*s) ↔ z∈Icc lo hi) ∧
        (∀ z∈Icc lo hi,merit z≤merit (if B<A then hi else lo) ∧
          (merit z=merit (if B<A then hi else lo) ↔ A=B ∨ z=(if B<A then hi else lo))) ∧
        lo≤hi := by
  intro S U C D A B
  have ep := err.1; have eq : 0<1-e := by linarith only [err.2]
  have hp := sub_pos.mpr fill.2
  have sp : 0<S := by dsimp only [S]; positivity
  have up : 0<U := by
    have z : U=h+(1-h)*((1-e)^3+e^3) := by dsimp only [U,S]; ring
    rw [z]
    exact add_pos_of_nonneg_of_pos fill.1 (mul_pos hp (add_pos (pow_pos eq _) (pow_pos ep _)))
  have split : A=1-e := by dsimp only [A,C,S]; field_simp
  have gap : (B-A)*U=(1-2*e)*(2*(1-h)*e*(1-e)-h)/2 := by
    rw [split,sub_mul]; change D/U*U-_= _; rw [div_mul_cancel₀ _ up.ne']; dsimp only [D,U,S]; ring
  have factor : 0<1-2*e := by linarith only [err.2]
  have rev : B<A ↔ 2*(1-h)*e*(1-e)<h := by
    constructor
    · intro less; by_contra! no; linarith only [gap,mul_neg_of_neg_of_pos (sub_neg.mpr less) up,
        mul_nonneg factor.le (sub_nonneg.mpr no)]
    · intro less; by_contra! no; linarith only [gap,mul_nonneg (sub_nonneg.mpr no) up.le,
        mul_neg_of_pos_of_neg factor (sub_neg.mpr less)]
  refine ⟨sp,up,split,rev,by linarith only [split],?_,?_⟩
  · rw [split,show 1-(1-e)=e by ring]; dsimp only [S]; field_simp [ep.ne',eq.ne']; ring
  · intro m hm lo hi merit
    have non : lo≤hi := by
      apply max_le <;> apply le_min <;> first
        | exact sp.le | exact hm.1 | dsimp only [U]; linarith only [hm.2,up]
    refine ⟨?_,?_,non⟩
    · intro z; constructor
      · rintro ⟨s,u,hs,hu,total,rfl⟩
        have ul := mul_le_mul_of_nonneg_left hu.2 up.le
        exact ⟨max_le (mul_nonneg sp.le hs.1) (by linarith only [total,ul]),
          le_min (by linarith only [mul_le_mul_of_nonneg_left hs.2 sp.le])
            (by linarith only [total,mul_nonneg up.le hu.1])⟩
      · rintro ⟨lb,ub⟩; obtain ⟨zp,mz⟩ := max_le_iff.mp lb; obtain ⟨zs,zm⟩ := le_min_iff.mp ub
        refine ⟨z/S,(m-z)/U,⟨div_nonneg zp sp.le,(div_le_one sp).mpr zs⟩,
          ⟨div_nonneg (sub_nonneg.mpr zm) up.le,(div_le_one up).mpr (by linarith only [mz])⟩,
          ?_,?_⟩ <;> field_simp; ring
    · intro z hz; let k := if B<A then hi else lo
      have diff : merit k-merit z=(A-B)*(k-z) := by dsimp only [merit]; ring
      have nn : 0≤(A-B)*(k-z) := by
        by_cases ord : B<A
        · change 0≤(A-B)*((if B<A then hi else lo)-z); rw [ite_eq_left ord]
          exact mul_nonneg (sub_nonneg.mpr ord.le) (sub_nonneg.mpr hz.2)
        · change 0≤(A-B)*((if B<A then hi else lo)-z); rw [ite_eq_right ord]
          exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (le_of_not_gt ord))
            (sub_nonpos.mpr hz.1)
      refine ⟨by linarith only [diff,nn],?_⟩; change merit z=merit k ↔ A=B ∨ z=k
      constructor
      · intro equal; have zero : (A-B)*(k-z)=0 := by rw [←diff,equal,sub_self]
        rcases mul_eq_zero.mp zero with l|r
        · exact Or.inl (sub_eq_zero.mp l)
        · exact Or.inr (sub_eq_zero.mp r).symm
      · rintro (eq|rfl)
        · dsimp only [merit]; rw [eq]; ring
        · rfl

end InformationTheory
