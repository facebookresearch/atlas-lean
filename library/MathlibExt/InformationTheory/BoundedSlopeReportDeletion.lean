/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Deleting incompatible readings under a bounded-slope calibration

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate errors, pp. 132–134. Vadhan counts coordinate errors relative
to a received word. Interval-valued readings, monotone calibration and the deletion and prediction
criteria are proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BoundedSlopeReportDeletion
open Finset
variable {I : Type*}

/-- **One-sided allowance for a calibration.** A higher input may raise the output
by at most the input gap times the slope cap; a lower input may not raise it at all.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate errors, pp. 132–134. Vadhan measures errors at read
positions. This directed allowance for an ordered calibration is defined here. -/
noncomputable def allowance (K x y : ℝ) := K*max (x-y) 0

/-- **Retained interval readings and sharp prediction.** A nondecreasing real calibration with
nonnegative slope bound fits all retained intervals exactly when no ordered pair violates the
directed allowance, including a site's comparison with itself. Thus a set of discarded coordinates
works exactly when it meets every incompatible pair. For an already compatible retained family and
one new input, a proposed reading can be attained precisely when it meets both directed
inequalities with every retained interval. Empty retained sets allow any reading; tags may repeat.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, received words and coordinate errors, pp. 132–134. Vadhan counts discrepancies in received
words. This bounded-slope interval calibration and its exact deletion and prediction tests are
proved here. -/
theorem extension [DecidableEq I] (R : Finset I) (x l h : I → ℝ) (K : ℝ) (pos : 0 ≤ K) :
    let legal := fun f : ℝ → ℝ ↦ ∀ s t,f s-f t≤allowance K s t
    let fit := fun S : Finset I ↦ ∃ f,legal f ∧ ∀ i ∈ S,l i≤f (x i) ∧ f (x i)≤h i
    let good := fun S : Finset I ↦ ∀ i ∈ S,∀ j ∈ S,l i-h j≤allowance K (x i) (x j)
    (∀ D : Finset I,fit (R \ D) ↔ ∀ i ∈ R,∀ j ∈ R,allowance K (x i) (x j)<l i-h j → i∈D ∨ j∈D) ∧
      ∀ S : Finset I,good S → ∀ u z : ℝ,
        (∃ f,legal f ∧ f u=z ∧ ∀ i ∈ S,l i≤f (x i) ∧ f (x i)≤h i) ↔
          ∀ i ∈ S,l i-z≤allowance K (x i) u ∧ z-h i≤allowance K u (x i) := by
  classical
  intro legal fit good
  have zero t : allowance K t t=0 := by simp [allowance]
  have nn s t : 0≤allowance K s t := mul_nonneg pos (le_max_right ..)
  have tri s t u : allowance K s u≤allowance K s t+allowance K t u := by
    dsimp only [allowance]; rw [← mul_add]; apply mul_le_mul_of_nonneg_left _ pos
    exact max_le (by linarith [le_max_left (s-t) 0,le_max_left (t-u) 0])
      (add_nonneg (le_max_right ..) (le_max_right ..))
  have env (S : Finset I) (ne : S.Nonempty) : ∃ F : ℝ → ℝ,legal F ∧
      (∀ i ∈ S,l i≤F (x i)) ∧ ∀ v t,(∀ i ∈ S,l i-allowance K (x i) v≤t) → F v≤t := by
    let F := fun v ↦ S.sup' ne (fun i ↦ l i-allowance K (x i) v)
    have low i (hi : i∈S) v : l i-allowance K (x i) v≤F v :=
      le_sup' (fun j ↦ l j-allowance K (x j) v) hi
    refine ⟨F,?_,?_,fun v t b ↦ sup'_le ne _ b⟩
    · intro s t; apply sub_le_iff_le_add.mpr; apply sup'_le; intro i hi
      linarith only [low i hi t,tri (x i) s t]
    · intro i hi; simpa only [zero,sub_zero] using low i hi (x i)
  have iffFit S : fit S ↔ good S := by
    constructor
    · rintro ⟨f,ok,read⟩ i hi j hj; linarith only [(read i hi).1,(read j hj).2,ok (x i) (x j)]
    · intro ok; rcases S.eq_empty_or_nonempty with rfl|ne
      · exact ⟨fun _ ↦ 0,fun s t ↦ by simpa using nn s t,by simp⟩
      obtain ⟨F,hF,lo,up⟩ := env S ne
      exact ⟨F,hF,fun i hi ↦ ⟨lo i hi,up _ _ fun j hj ↦ by linarith only [ok j hj i hi]⟩⟩
  constructor
  · intro D; rw [iffFit]; dsimp [good]; simp only [mem_sdiff]; constructor
    · intro ok i hi j hj lt; by_contra! n; exact (not_lt_of_ge (ok i ⟨hi,n.1⟩ j ⟨hj,n.2⟩)) lt
    · intro cover i hi j hj; by_contra! lt; exact (cover i hi.1 j hj.1 lt).elim hi.2 hj.2
  · intro S ok u z; constructor
    · rintro ⟨f,leg,atU,bounds⟩ i hi; rw [← atU]; constructor <;>
        linarith only [leg (x i) u,leg u (x i),(bounds i hi).1,(bounds i hi).2]
    · intro v; rcases S.eq_empty_or_nonempty with rfl|ne
      · exact ⟨fun _ ↦ z,fun a b ↦ by simpa using nn a b,rfl,by simp⟩
      obtain ⟨F,hF,lo,up⟩ := env S ne; let f := fun t ↦ max (F t) (z-allowance K u t)
      have fz : f u=z := by
        dsimp [f]; rw [zero,sub_zero]; apply max_eq_right; apply up
        intro i hi; linarith only [(v i hi).1]
      refine ⟨f,?_,fz,?_⟩
      · intro s t; apply sub_le_iff_le_add.mpr; apply max_le
        · linarith only [hF s t,le_max_left (F t) (z-allowance K u t)]
        · linarith only [tri u s t,le_max_right (F t) (z-allowance K u t)]
      · intro i hi; refine ⟨(lo i hi).trans (le_max_left ..),max_le (up _ _ ?_) ?_⟩
        · intro j hj; linarith only [ok j hj i hi]
        · linarith only [(v i hi).2]

end MathlibExt.InformationTheory.BoundedSlopeReportDeletion
