/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Duration-indexed pricing for a two-class service queue -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.DurationTicketPriority
open Finset

/-- **Mean waiting time of a job in a two-class queue.** All jobs arrive together.
Serve priority class $S$ completely before the remainder and use fair pairwise
orders within each class. For job $i$ with duration $d_i$, subtract its own service
from the relevant workloads. No time is counted after its service begins.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.5, p. 83, describes randomized
choices. The service classes and waiting charges are specified here. -/
def wait {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ) (S : Finset I) (i : I) :=
  ((∑ j ∈ S, d j) + (if i ∈ S then 0 else ∑ j, d j) - d i) / 2

/-- **Charging for duration as well as displaced workload implements an efficient priority class.**
Every job has positive duration and positive unit waiting charge. With at least
two jobs, taking its fair-order private time saving of half the other workload as
input, the efficient group contains exactly the jobs whose charge-to-duration
ratio exceeds the workload-weighted mean of the ratios, with either choice at
equality. A priority ticket costing half the product of the mean ratio, the job's
duration and the other workload implements every efficient assignment with the
same weak tie convention. A single unadjusted fee need not work: with durations
$(1,5,4)$ and charges $(2,5,8)$ the middle job is inefficient in priority but
would pay more than the first job, which must be prioritized.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 4.3.4, p. 83, gives the alternative
payoff comparison. The social criterion and ticket design are derived here. -/
theorem tickets {I : Type*} [Fintype I] [DecidableEq I] (d w : I → ℝ)
    (dp : ∀ i, 0 < d i) (wp : ∀ i, 0 < w i) (other : ∀ i, d i < ∑ j, d j) :
    let D := ∑ j, d j; let W := ∑ j, w j; let cost := fun S => ∑ i, w i * wait d S i
    let value := fun i => w i * (D - d i) / 2
    let fee := fun i => W / D * d i * (D - d i) / 2
    let selects := fun (S : Finset I) (q : I → ℝ) =>
      (∀ i ∈ S, q i≤value i) ∧ ∀ i ∉ S, value i≤q i
    (∀ S : Finset I, ((∀ T, cost S≤cost T) ↔ selects S fee) ∧
      (selects S fee ↔ (∀ i ∈ S, W * d i≤D * w i) ∧ ∀ i ∉ S, D * w i≤W * d i)) ∧
      (∀ i, 0<value i) ∧ ¬∃ f : ℝ, f≤2 * (10 - 1) / 2 ∧ 5 * (10 - 5) / 2≤f := by
  classical
  intro D W cost value fee selects
  let gain := fun i => D * w i - W * d i
  let score := fun S : Finset I => ∑ i ∈ S, gain i
  have form S : 2 * (cost ∅-cost S)=score S := by
    have changeCost i : 2 * (w i * wait d ∅ i - w i * wait d S i)=
        (if i ∈ S then D * w i else 0) - w i * (∑ j ∈ S, d j) := by
      simp only [wait, sum_empty, notMem_empty,↓reduceIte, D]; split_ifs <;> ring
    dsimp only [cost]; rw [← sum_sub_distrib, mul_sum]; simp_rw [changeCost]
    rw [sum_sub_distrib,← sum_mul]; dsimp only [score, gain, W]; rw [sum_sub_distrib, mul_sum]
    simp
  have ranks S : selects S fee ↔ (∀ i ∈ S, W * d i≤D * w i) ∧ ∀ i ∉ S, D * w i≤W * d i := by
    have compare i : (fee i≤value i ↔ W * d i≤D * w i) ∧ (value i≤fee i ↔ D * w i≤W * d i) := by
      have od := sub_pos.mpr (other i); have total := (dp i).trans (other i)
      have id : W / D * d i * D=W * d i := by rw [mul_right_comm, div_mul_cancel₀ _ total.ne']
      dsimp [fee, value]; constructor <;> rw [div_le_div_iff_of_pos_right (by norm_num),
        mul_le_mul_iff_left₀ od,← mul_le_mul_iff_left₀ total, id, mul_comm (w i) D]
    constructor <;> rintro ⟨l, r⟩
    · exact ⟨fun i hi => (compare i).1.1 (l i hi), fun i hi => (compare i).2.1 (r i hi)⟩
    · exact ⟨fun i hi => (compare i).1.2 (l i hi), fun i hi => (compare i).2.2 (r i hi)⟩
  refine ⟨?_, fun i => div_pos (mul_pos (wp i) (sub_pos.mpr (other i))) (by norm_num),
    by norm_num; intro t ht; linarith⟩
  intro S; refine ⟨?_, ranks S⟩; rw [ranks]; constructor
  · intro opt; constructor
    · intro i hi; have e := opt (S.erase i)
      have rem := sum_erase_add (s := S) gain hi
      change score (S.erase i) + gain i=score S at rem; dsimp only [gain] at rem
      linarith only [form S, form (S.erase i), rem, e]
    · intro i hi; have e := opt (insert i S)
      have add : score (insert i S)=gain i + score S := sum_insert hi
      dsimp only [gain] at add; linarith only [form S, form (insert i S), add, e]
  · rintro ⟨l, r⟩ T; have mono : score T≤score S := by
      have rewriteSum (U : Finset I) : (∑ i, if i ∈ U then gain i else 0)=score U := by simp [score]
      rw [← rewriteSum,← rewriteSum]; apply sum_le_sum; intro i _; split_ifs with ti si si
      · rfl
      · exact sub_nonpos.mpr (r i si)
      · exact sub_nonneg.mpr (l i si)
      · rfl
    linarith only [form S, form T, mono]

end MathlibExt.GameTheory.DurationTicketPriority
