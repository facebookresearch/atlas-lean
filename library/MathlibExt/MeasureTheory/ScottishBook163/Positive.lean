/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.InductionStep
public import MathlibExt.MeasureTheory.ScottishBook163.Mass

/-!
# The positive lower bound survives every truncation

For every starting level `q` and truncation `p`, the cost of the whole product at `stage q p`
is at least `threshold q`. At every limiting level `k`, `limitCost k ⊤ ≥ 16`; in particular,
the level-one real submeasure satisfies `mass ⊤ > 0`.

## References

* [M. Talagrand, *Maharam's problem* (§5, Theorem 5.1; §6, Corollary 6.2)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter TopologicalSpace
open scoped ENNReal NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- Uniform whole-space lower bound on each finite approximation. -/
theorem threshold_le_stage (q p : ℕ) : ↑(threshold q) ≤ coverCost (stage q p) ⊤ := by
  classical
  by_cases hqp : q < p
  · have hnext := threshold_le_stage (q + 1) p
    by_contra! hlt
    obtain ⟨F, hF, hc⟩ := coverCost_lt_iff.mp hlt
    let A := F.filter fun x ↦ x ∈ thinFamily q (coverCost (stage (q + 1) p))
    let B := F \ A
    have hAB : A ⊆ F := filter_subset _ _
    let e : Fin A.card ≃ A := (Fintype.equivFinOfCardEq (Fintype.card_coe A)).symm
    let X (i : Fin A.card) := (e i).val
    let Y (j : B) := j.val
    have hcheap : (∑ i, (X i).weight) + (∑ j, (Y j).weight) < threshold q := by
      have ha : (∑ i, (X i).weight) = ∑ j : A, j.val.weight := e.sum_comp (fun j ↦ j.val.weight)
      rw [ha, sum_coe_sort, show (∑ j, (Y j).weight) = ∑ j ∈ B, j.weight from sum_coe_sort _ _]
      rw [add_comm, sum_sdiff hAB]
      exact_mod_cast hc
    have hy (j : B) : Y j ∈ stage (q + 1) p := by
      obtain ⟨hj, hn⟩ := mem_sdiff.mp j.property
      have h := hF.1 hj
      rw [stage_eq_union] at h
      exact h.elim id fun ht ↦ (hn (mem_filter.mpr ⟨hj, by simpa [newMarks, hqp] using ht⟩)).elim
    apply no_split_cover X Y (fun i ↦ (mem_filter.mp (e i).property).2) hy hcheap hnext
    intro a
    have ha : a ∈ (↑(F.sup Mark.carrier) : Set Point) := hF.2 (Set.mem_univ a)
    simp only [Clopens.coe_finset_sup, Set.mem_iUnion] at ha
    obtain ⟨x, hx, hax⟩ := ha
    by_cases hm : x ∈ A
    · obtain ⟨i, hi⟩ := e.surjective ⟨x, hm⟩
      refine Or.inl ⟨i, ?_⟩
      unfold X
      rw [hi]
      exact hax
    · exact Or.inr ⟨⟨x, mem_sdiff.mpr ⟨hx, hm⟩⟩, hax⟩
  · rw [stage, Nat.sub_eq_zero_of_le (Nat.le_of_not_gt hqp), stages]
    exact (show (threshold q : ℝ≥0∞) ≤ 32 by exact_mod_cast threshold_le q).trans baseCost_top
termination_by p - q

/-- The ultrafilter-limit price of the whole product is at least sixteen at every level. -/
theorem sixteen_le_limitCost (k : ℕ) : 16 ≤ limitCost k ⊤ := by
  refine le_limitCost_of_eventually (Eventually.of_forall fun p ↦ ?_)
  exact (show (16 : ℝ≥0∞) ≤ threshold k by exact_mod_cast le_threshold k).trans
    (threshold_le_stage k p)

/-- In particular the real-valued limiting submeasure is nonzero. -/
theorem mass_top_pos : 0 < mass ⊤ := by
  have h : (16 : ℝ) ≤ mass ⊤ := by
    simpa [mass] using ENNReal.toReal_mono (limitCost_ne_top 1 ⊤) (sixteen_le_limitCost 1)
  linarith

end MathlibExt.MeasureTheory.Talagrand
