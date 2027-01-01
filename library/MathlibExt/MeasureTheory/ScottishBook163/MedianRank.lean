/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.LimitProjection

/-!
# The first rank capturing half the marked coordinates

If fewer than a quarter of the indices of `I` are at or before `m`, there is a rank `r` with
at least a quarter in `(m,r]` and at least a quarter after every `j` with `m ≤ j < r`. For a
limiting mark of weight less than `16`, retaining at least a quarter of its indices after `j`
bounds the cost of every rank-`j` prefix pullback by twice its weight.

## References

* [M. Talagrand, *Maharam's problem* (§6, proof of Lemma 6.5)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter
open scoped NNReal ENNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Number of coordinates up to and including a rank. -/
def earlyCount (I : Finset ℕ) (m : ℕ) : ℕ := (I.filter (· ≤ m)).card

/-- Number of coordinates strictly after a rank. -/
def lateCount (I : Finset ℕ) (m : ℕ) : ℕ := (I.filter (m < ·)).card

/-- Number of coordinates in the half-open interval `(m,n]`. -/
def middleCount (I : Finset ℕ) (m n : ℕ) : ℕ := (I.filter (fun i ↦ m < i ∧ i ≤ n)).card

/-- Cutting the indices at one rank partitions them into early and late coordinates. -/
theorem early_add_late (I : Finset ℕ) (m : ℕ) : earlyCount I m + lateCount I m = I.card := by
  simpa [earlyCount, lateCount, not_le] using I.card_filter_add_card_filter_not (· ≤ m)

/-- The indices after `m` split into those through `n` and those after `n`. -/
theorem middle_add_late (I : Finset ℕ) {m n : ℕ} (hmn : m ≤ n) :
    middleCount I m n + lateCount I n = lateCount I m := by
  have h := (I.filter (m < ·)).card_filter_add_card_filter_not (· ≤ n)
  simp only [filter_filter] at h
  have he : I.filter (fun i ↦ m < i ∧ ¬i ≤ n) = I.filter (n < ·) := by
    apply filter_congr
    intro i _; omega
  simpa only [earlyCount, middleCount, lateCount, he] using h

/-- Ending the middle interval at the largest marked coordinate includes every late coordinate. -/
theorem middle_at_sup (I : Finset ℕ) (m : ℕ) : middleCount I m (I.sup id) = lateCount I m := by
  unfold middleCount lateCount
  congr 1
  exact filter_congr fun i hi ↦ and_iff_left (show i ≤ I.sup id from le_sup (f := id) hi)

/-- Each non-early mark has a rank at which we can inexpensively project it, and is still
inexpensively projectable past every previous rank above `m`. -/
theorem exists_middle_rank (I : Finset ℕ) (m : ℕ) (h : 4 * earlyCount I m < I.card) :
    ∃ r, I.card ≤ 4 * middleCount I m r ∧ ∀ j, m ≤ j → j < r → I.card ≤ 4 * lateCount I j := by
  have he : ∃ r, I.card ≤ 2 * middleCount I m r := by
    refine ⟨I.sup id, ?_⟩
    rw [middle_at_sup]
    have htot := early_add_late I m
    omega
  refine ⟨Nat.find he, by have h' := Nat.find_spec he; omega, ?_⟩
  intro j hmj hj
  have hj' := Nat.find_min he hj
  have h1 := early_add_late I m
  have h2 := middle_add_late I hmj
  omega

/-- A tail projection need not specify an upper rank: take the largest marked index. -/
theorem cost_pin_le {k : ℕ} {x : Mark Event} (hx : x ∈ limitFamily k) (hw : x.weight < 16)
    (j : ℕ) (u : Point) (hc : x.indices.card ≤ 4 * lateCount x.indices j) :
    cost k (pinPreimage j u x.carrier) ≤ 2 * x.weight := by
  rw [← middle_at_sup] at hc
  obtain ⟨A, _, _, h, hA⟩ := project_limit hx hw j _ u hc
  exact (cost_mono _ h).trans hA

/-- Each limiting mark has a nonempty index set with no rank-zero coordinate. -/
theorem indices_valid {k : ℕ} {x : Mark Event} (hx : x ∈ limitFamily k) :
    x.indices.Nonempty ∧ 0 ∉ x.indices := by
  obtain ⟨p, hp⟩ := (eventually_mem_stage hx).exists
  refine ⟨?_, zero_notMem_indices hp⟩
  by_cases hb : x ∈ baseFamily
  · exact hb.choose_spec.2.1
  · obtain ⟨_, _, _, h⟩ := exists_layer_of_mem_stage hb k p hp
    exact h.1

end MathlibExt.MeasureTheory.Talagrand
