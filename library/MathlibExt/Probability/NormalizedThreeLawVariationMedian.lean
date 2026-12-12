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
# Variation medians on the probability simplex

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan gives the half-norm formula for statistical
distance. The three-source optimization and normalization penalty are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.NormalizedThreeLawVariationMedian
open Finset

/-- **Total absolute discrepancy against three laws in sorted coordinates.** At
one label write the three masses from smallest to largest. Sorting may give a different
ordering at each label. This sum is twice the sum of the three variation distances.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan expresses statistical difference by absolute
discrepancies. The three-source objective is defined here. -/
noncomputable def cost {I : Type*} [Fintype I] (l m u x : I → ℝ) :=
  ∑ i,(|x i-l i|+|x i-m i|+|x i-u i|)

private theorem between {I : Type*} [Fintype I] (a b : I → ℝ) (le : ∀ i, a i ≤ b i)
    (lo : (∑ i, a i) ≤ 1) (hi : 1 ≤ ∑ i, b i) :
    ∃ x : I → ℝ,(∑ i,x i)=1 ∧ ∀ i,a i ≤ x i ∧ x i ≤ b i := by
  classical
  let A := ∑ i,a i; let B := ∑ i,b i
  change A ≤ 1 at lo; change 1 ≤ B at hi
  by_cases eq : A=B
  · exact ⟨a,le_antisymm lo (show 1 ≤ A by rwa [eq]),fun i ↦ ⟨le_rfl,le i⟩⟩
  · have pos : 0 < B-A := sub_pos.mpr (lt_of_le_of_ne (lo.trans hi) eq)
    let t := (1-A)/(B-A)
    have low : 0 ≤ t := div_nonneg (sub_nonneg.mpr lo) pos.le
    have top : t ≤ 1 := (div_le_one pos).mpr (by linarith)
    refine ⟨fun i ↦ a i+t*(b i-a i),?_,?_⟩
    · rw [sum_add_distrib,← mul_sum,sum_sub_distrib]; change A+t*(B-A)=1
      dsimp [t]; field_simp; ring
    · intro i; have d := sub_nonneg.mpr (le i)
      exact ⟨by nlinarith only [mul_nonneg low d],
        by nlinarith only [mul_nonneg (sub_nonneg.mpr top) d]⟩

private theorem scalar (l m u x : ℝ) (a : l ≤ m) (b : m ≤ u) :
    let f := |x-l|+|x-m|+|x-u|
    let g := u-l+(x-m); let h := u-l+(m-x)
    (g ≤ f ∧ (f=g ↔ m ≤ x ∧ x ≤ u)) ∧ (h ≤ f ∧ (f=h ↔ l ≤ x ∧ x ≤ m)) := by
  dsimp only; simp only [abs_eq_max_neg,max_def]; split_ifs <;> grind only

/-- **The median mass defect gives the exact normalization penalty.** Let the
three sorted coordinate masses be nonnegative. Assume their lower and upper envelopes
bracket total mass one, as always holds for three probability laws. If the medians sum
to at most one, every optimizer lies between median and maximum at every coordinate.
Otherwise it lies between minimum and median. In either case a normalized law in the
indicated box attains the minimum cost.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, statistical difference, p. 169. Vadhan gives the half-norm identity for two laws. The
penalty and all minimizers for the three-law problem are proved here. -/
theorem optimum {I : Type*} [Fintype I] (l m u : I → ℝ) (pos : ∀ i, 0 ≤ l i)
    (lm : ∀ i, l i ≤ m i) (mu : ∀ i, m i ≤ u i) (low : (∑ i, l i) ≤ 1) (high : 1 ≤ ∑ i, u i) :
    let M := ∑ i,m i; let span := ∑ i,(u i-l i)
    let best := span+|1-M|
    let law := fun x : I → ℝ ↦ (∑ i,x i)=1 ∧ ∀ i,0 ≤ x i
    (∃ x,law x ∧ cost l m u x=best) ∧ ∀ x,law x → best ≤ cost l m u x ∧
      (cost l m u x=best ↔ ∀ i,if M ≤ 1 then m i ≤ x i ∧ x i ≤ u i else l i ≤ x i ∧ x i ≤ m i) := by
  classical
  intro M span best law
  let L := fun i ↦ if M ≤ 1 then m i else l i
  let U := fun i ↦ if M ≤ 1 then u i else m i
  have box : ∃ x : I → ℝ,(∑ i,x i)=1 ∧ ∀ i,L i ≤ x i ∧ x i ≤ U i := by
    by_cases s : M ≤ 1
    · simpa [L,U,s] using between m u mu s high
    · simpa [L,U,s] using between l m lm low (le_of_not_ge s)
  have calcCost (x : I → ℝ) (hx : (∑ i,x i)=1) : best ≤ cost l m u x ∧
      (cost l m u x=best ↔ ∀ i,L i ≤ x i ∧ x i ≤ U i) := by
    let f := fun i ↦ |x i-l i|+|x i-m i|+|x i-u i|
    let g := fun i ↦ (u i-l i)+(if M ≤ 1 then x i-m i else m i-x i)
    have total : (∑ i,g i)=best := by
      by_cases e : M ≤ 1
      · simp only [g,e,ite_true,sum_add_distrib,sum_sub_distrib,hx,best,
          abs_of_nonneg (sub_nonneg.mpr e),span,M]
      · simp only [g,e,ite_false,sum_add_distrib,sum_sub_distrib,hx,best,
          abs_of_neg (sub_neg.mpr (lt_of_not_ge e)),span,M]
        ring
    have cells i : g i ≤ f i ∧ (f i=g i ↔ L i ≤ x i ∧ x i ≤ U i) := by
      have z := scalar (l i) (m i) (u i) (x i) (lm i) (mu i)
      by_cases e : M ≤ 1
      · simpa only [e,ite_true,f,g,L,U] using z.1
      · simpa only [e,ite_false,f,g,L,U] using z.2
    rw [← total]; change (∑ i,g i) ≤ ∑ i,f i ∧ _
    refine ⟨sum_le_sum (fun i _ ↦ (cells i).1),?_⟩
    constructor
    · intro eq i; have v : ∀ j ∈ univ,g j=f j :=
                        (sum_eq_sum_iff_of_le (fun j _ ↦ (cells j).1)).mp eq.symm
      exact (cells i).2.mp (v i (mem_univ i)).symm
    · intro h; exact sum_congr rfl (fun i _ ↦ (cells i).2.mpr (h i))
  obtain ⟨z,one,bounds⟩ := box
  refine ⟨⟨z,⟨one,?_⟩,(calcCost z one).2.mpr bounds⟩,?_⟩
  · intro i; have le := (bounds i).1; dsimp [L] at le; split_ifs at le <;> linarith [pos i,lm i]
  · intro x hx; have c := calcCost x hx.1; by_cases s : M ≤ 1 <;> simpa [L,U,s] using c

end MathlibExt.Probability.NormalizedThreeLawVariationMedian
