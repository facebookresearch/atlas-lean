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
# Statistical distance with one noisy bit about the seed

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169; §6.2.1, strong extractors, pp. 178–179. Vadhan compares
joint seed-output laws. The one-bit asymmetric reporting constraint and the sharp optimized
separation are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.AsymmetricOneBitSeedTag
open Finset

/-- **Separation with a single binary tag read through a noisy seed-dependent channel.**
At each seed let $d$ be its weighted contribution to the difference for output one. The
seed marginal is shared, so the difference for zero is its negative. The high-tag or low-tag
response probability is selected by the transmitted bit. Summing absolute contributions
for the two reported tag cells gives the joint total variation.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169; §6.2.1, strong extractors, pp. 178–179. Vadhan measures
statistical difference and retains a public seed for strong extraction. The noisy binary seed-tag
observation is defined here. -/
noncomputable def separation {I : Type*} [Fintype I] (d l h : I → ℝ) (b : I → Bool) :=
  let x := ∑ i,d i*(if b i then h i else l i)
  |x|+|(∑ i,d i)-x|

/-- **The sharp noisy-tag advantage is the larger of the absolute hidden-output discrepancy and
the absolute signed offset plus the available response span.**
Fix two binary-output experiments with the same finite seed marginal. At each seed suppose
the high response is at least the low response, with identical readout in both experiments.
Laws and read probabilities enter only through their signed discrepancies and the two
response levels. Opposite sign assignments produce the two extreme tilted discrepancies;
one attains the maximum separation. A tag is useless for every assignment precisely when
its largest possible signed excursion does not exceed the absolute hidden-output discrepancy.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169; §6.2.1, strong extractors, pp. 178–179. Vadhan compares
joint laws with a public seed. The optimized one-bit noisy disclosure and its usefulness
criterion are proved here. -/
theorem optimum {I : Type*} [Fintype I] (d l h : I → ℝ) (order : ∀ i, l i ≤ h i) :
    let D := ∑ i,d i; let offset := ∑ i,(h i+l i-1)*d i; let span := ∑ i,(h i-l i)*|d i|
    let tag := fun i ↦ decide (0 ≤ d i); let opp := fun i ↦ !(tag i)
    let R := separation d l h
    (∀ b,R b ≤ max |D| (|offset|+span)) ∧
      max (R tag) (R opp)=max |D| (|offset|+span) ∧
      ((∀ b,R b=|D|) ↔ |offset|+span ≤ |D|) := by
  classical
  intro D offset span tag opp R
  let S := fun (b : I → Bool) ↦ ∑ i,(if b i then 1 else -1)*(h i-l i)*d i
  have non : 0 ≤ span := sum_nonneg (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (order i)) (abs_nonneg _))
  have form (b : I → Bool) : R b=max |D| |offset+S b| := by
    let x := ∑ i,d i*(if b i then h i else l i)
    have e : offset+S b=2*x-D := by
      dsimp only [offset,S,x,D]; rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
      apply sum_congr rfl; intro i _; cases b i <;> simp <;> ring
    rw [e]; change |x|+|D-x|=_
    simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith
  have bounds b : |S b| ≤ span := by
    apply (abs_sum_le_sum_abs _ _).trans; apply sum_le_sum; intro i _
    cases b i <;> simp [abs_mul,abs_of_nonneg (sub_nonneg.mpr (order i)),
      abs_of_nonpos (sub_nonpos.mpr (order i))]
  have ext1 : S tag=span := by
    apply sum_congr rfl; intro i _; by_cases e : 0 ≤ d i
    · simp [tag,e,abs_of_nonneg e]
    · simp [tag,e,abs_of_neg (lt_of_not_ge e)]; ring
  have ext2 : S opp= -span := by
    rw [← ext1]; dsimp only [S,opp]; rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _
    by_cases e : tag i=true
    · simp [e]; ring
    · have z : tag i=false := Bool.eq_false_iff.mpr e; simp [z]; ring
  have lim b : R b ≤ max |D| (|offset|+span) := by
    rw [form]; apply max_le_max_left; exact (abs_add_le ..).trans (add_le_add_right (bounds b) _)
  have sharp : max (R tag) (R opp)=max |D| (|offset|+span) := by
    rw [form,form,ext1,ext2]; simp only [abs_eq_max_neg,max_def]; split_ifs <;> linarith
  refine ⟨lim,sharp,⟨?_,?_⟩⟩
  · intro none; rw [none,none,max_self] at sharp; exact sharp ▸ le_max_right ..
  · intro small b
    apply le_antisymm ((lim b).trans (max_le le_rfl small)); rw [form]; exact le_max_left ..

end MathlibExt.Probability.AsymmetricOneBitSeedTag
