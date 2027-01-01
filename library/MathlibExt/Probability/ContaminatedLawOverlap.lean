/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion
import Mathlib.Tactic

/-!
# Exact separation of contaminated laws

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan introduces statistical distance and its
half-norm identity. The optimization with two retained subprobability floors and its explicit
optimizers are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.ContaminatedLawOverlap
open Finset
variable {I : Type*} [Fintype I]

/-- **Probability completions of a mass floor.** Complete a prescribed nonnegative table
by adding mass, never removing any, until the finite total is one: `x` completes `p` when
`p i ≤ x i` for every atom `i` and the values of `x` sum to one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. The source introduces finite statistical distance.
This completion constraint is defined here. -/
def Completes (p x : I → ℝ) := (∀ i, p i ≤ x i) ∧ ∑ i, x i = 1

/-- **Positive excess.** The positive excess of `x` over `y` is the sum over all atoms `i`
of the positive part `max (x i - y i) 0`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Lemma 6.3 identifies distance with the half-norm.
This is the directed sum `MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv`. -/
noncomputable abbrev excess (x y : I → ℝ) :=
  MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv x y

private lemma excessEq (x y : I → ℝ) (hy : ∑ i, y i = 1) :
    excess x y = (∑ i, max (x i) (y i))-1 := by
  rw [← hy,← sum_sub_distrib]; apply sum_congr rfl; intro i _; grind

private lemma between (p m : I → ℝ) (le : ∀ i, p i ≤ m i) (hp : ∑ i, p i ≤ 1)
    (hm : 1 ≤ ∑ i, m i) : ∃ x, Completes p x ∧ ∀ i, x i ≤ m i := by
  let a := 1-∑ i,p i; let b := ∑ i,(m i-p i)
  have ha : 0 ≤ a := sub_nonneg.mpr hp
  have ab : a ≤ b := by dsimp [a,b]; rw [sum_sub_distrib]; linarith
  have hb := ha.trans ab
  have z : a/b*b = a := by by_cases e : b=0 <;> simp [e]; linarith
  refine ⟨fun i ↦ p i + (a/b)*(m i-p i),⟨fun i ↦ ?_,?_⟩,fun i ↦ ?_⟩
  · have h := mul_nonneg (div_nonneg ha hb) (sub_nonneg.mpr (le i)); linarith
  · rw [sum_add_distrib,← mul_sum]; change _ + a/b*b = 1; rw [z]; dsimp [a]; ring
  · have h := mul_le_mul_of_nonneg_right (div_le_one_of_le₀ ab hb) (sub_nonneg.mpr (le i)); linarith

/-- **Closest completions and exact intersection threshold.** On a nonempty finite alphabet
let `p` and `q` be nonnegative tables, each with total mass at most one, and let `H` be the
sum over all atoms of `max (p i) (q i)`. Among all pairs of nonnegative completions `x` of `p`
and `y` of `q`, the least positive excess of `x` over `y` is `max (H - 1) 0`.
A common completion of `p` and `q` exists exactly when `H ≤ 1`.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§6.1.1, Definition 6.2 and Lemma 6.3, p. 169. Vadhan supplies the statistical distance notion,
not the mixture-neighborhood extremum. The lower bound and attaining completions are proved here.
-/
theorem separation [Nonempty I] (p q : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (sp : ∑ i, p i ≤ 1) (sq : ∑ i, q i ≤ 1) :
    let H := ∑ i, max (p i) (q i)
    IsLeast {d | ∃ x y, Completes p x ∧ Completes q y ∧ (∀ i, 0 ≤ x i ∧ 0 ≤ y i) ∧ d=excess x y}
      (max (H-1) 0) ∧ ((∃ x, Completes p x ∧ Completes q x) ↔ H ≤ 1) := by
  classical
  intro H; let m := fun i ↦ max (p i) (q i)
  have common : (∃ x, Completes p x ∧ Completes q x) ↔ H ≤ 1 := by
    constructor
    · rintro ⟨x,px,qx⟩; exact (sum_le_sum fun i _ ↦ max_le (px.1 i) (qx.1 i)).trans_eq px.2
    · intro h; let j := Classical.arbitrary I
      let x := fun i ↦ m i + if i=j then 1-H else 0
      have lo i : m i ≤ x i := by dsimp [x]; split_ifs <;> linarith
      have sx : ∑ i, x i = 1 := by
        dsimp [x]; rw [sum_add_distrib]; simp only [sum_ite_eq',mem_univ,ite_true]
        change H + _ = _; ring
      exact ⟨x,⟨fun i ↦ (le_max_left ..).trans (lo i),sx⟩,fun i ↦ (le_max_right ..).trans (lo i),sx⟩
  refine ⟨⟨?_,?_⟩,common⟩
  · by_cases h : H ≤ 1
    · obtain ⟨x,px,qx⟩ := common.mpr h
      exact ⟨x,x,px,qx,fun i ↦ ⟨(hp i).trans (px.1 i),(hq i).trans (qx.1 i)⟩,
        by simp [excess, MathlibExt.Combinatorics.Coding.LosslessCondenserExpansion.tv,
            sub_nonpos.mpr h]⟩
    · obtain ⟨x,px,xm⟩ := between p m (fun _ ↦ le_max_left ..) sp (le_of_not_ge h)
      obtain ⟨y,qy,ym⟩ := between q m (fun _ ↦ le_max_right ..) sq (le_of_not_ge h)
      have e i : max (x i) (y i) = m i :=
        le_antisymm (max_le (xm i) (ym i)) (max_le_max (px.1 i) (qy.1 i))
      refine ⟨x,y,px,qy,fun i ↦ ⟨(hp i).trans (px.1 i),(hq i).trans (qy.1 i)⟩,?_⟩
      rw [excessEq _ _ qy.2,max_eq_left (by linarith)]; simp_rw [e]; rfl
  · rintro _ ⟨x,y,px,qy,_,rfl⟩; apply max_le
    · rw [excessEq _ _ qy.2]
      exact sub_le_sub_right (sum_le_sum fun i _ ↦ max_le_max (px.1 i) (qy.1 i)) _
    · exact sum_nonneg fun i _ ↦ le_max_right _ _

end MathlibExt.Probability.ContaminatedLawOverlap
