/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.ChainsUnitParallelBatchingLateJobsChainsUnitParallelBatchingLateJobsMemNP

/-!
# Capacity and late-job tests for unit-time parallel batching
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace ChainsUnitParallelBatchingLateJobsChainsUnitParallelBatchingLateJobsMemNP

open MetaMathlibExt.Complexity.NPComplete
open ChainsUnitParallelBatchingLateJobs
open MetaMathlibExt.Complexity.NPComplete.TardyTasksUnitChains
  (Task deadline Prec ImmediatePredecessor)
open MetaMathlibExt.BitstringEncoding (bitEncode bitDecode bitDecode_bitEncode)

private abbrev jobs (b : ℕ) : ChainsUnitParallelBatchingLateJobsInstance :=
  (([1, 1, 1, 1], [(0, 2), (1, 3)], 2), b)

private theorem wellFormed_chains : TardyTasksUnitChains.WellFormed (jobs 2).1 := by
  refine ⟨by decide, by decide, by decide, by decide, { irrefl := ?_, trans := ?_ }, ?_, ?_⟩
  · unfold Prec
    decide
  · unfold Prec
    decide
  · unfold ImmediatePredecessor Prec
    decide
  · unfold ImmediatePredecessor Prec
    decide

private theorem wellFormed_jobs (b : ℕ) (hb : 0 < b) (hn : b < 4) : WellFormed (jobs b) :=
  ⟨wellFormed_chains, hb, hn⟩

private theorem two_batches : ChainsUnitParallelBatchingLateJobsFeasible (jobs 2) := by
  refine ⟨fun t => t.val / 2, fun u => ?_, by unfold Prec; decide, by decide⟩
  by_cases h₀ : u = 0
  · subst u
    decide
  by_cases h₁ : u = 1
  · subst u
    decide
  rw [Finset.filter_false_of_mem fun t _ ht => by
    have hm := t.isLt
    change t.val < 4 at hm
    change t.val / 2 = u at ht
    omega]
  simp

private theorem one_per_batch : ¬ ChainsUnitParallelBatchingLateJobsFeasible (jobs 1) := by
  rintro ⟨σ, hcap, _, hlate⟩
  let firstBatch := fun t : Task (jobs 1).1 => σ t = 0
  have hpartition := Finset.card_filter_add_card_filter_not (s := Finset.univ) firstBatch
  have hlate' : (Finset.univ.filter fun t => ¬firstBatch t).card ≤ 2 := by
    apply (Finset.card_le_card ?_).trans hlate
    intro t ht
    have hne : σ t ≠ 0 := (Finset.mem_filter.mp ht).2
    have hd := (by decide : ∀ k : Fin 4, deadline (jobs 1).1 k = 1) t
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [hd]
    exact Nat.succ_lt_succ (Nat.pos_of_ne_zero hne)
  have hs : (Finset.univ.filter firstBatch).card ≤ 1 := hcap 0
  have hfour : (Finset.univ : Finset (Task (jobs 1).1)).card = 4 := by decide
  have hsum := Nat.add_le_add hs hlate'
  rw [hpartition, hfour] at hsum
  omega

example :
    ∃ (p : Polynomial ℕ) (check : List Bool × List Bool → Bool),
      Cslib.Complexity.IsPolyTime check ∧
      (∃ w : List Bool, w.length ≤ p.eval (bitEncode (jobs 2)).length ∧
        check (bitEncode (jobs 2), w) = true) ∧
      ∀ w : List Bool, w.length ≤ p.eval (bitEncode (jobs 1)).length →
        check (bitEncode (jobs 1), w) = false := by
  obtain ⟨p, check, hpoly, h⟩ := chainsUnitParallelBatchingLateJobs_mem_NP
  have hy : chainsUnitParallelBatchingLateJobsDec (bitEncode (jobs 2)) = true := by
    simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode,
      wellFormed_jobs 2 (by decide) (by decide), two_batches]
  have hn : chainsUnitParallelBatchingLateJobsDec (bitEncode (jobs 1)) = false := by
    simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode, one_per_batch]
  refine ⟨p, check, hpoly, (h _).mp hy, fun w hw => ?_⟩
  cases hc : check (bitEncode (jobs 1), w) with
  | false => rfl
  | true => simpa [hn] using (h _).mpr ⟨w, hw, hc⟩

example : chainsUnitParallelBatchingLateJobsDec (bitEncode (jobs 4)) = false := by
  have hw : ¬ WellFormed (jobs 4) := fun h => (Nat.lt_irrefl 4) h.2.2
  simp [chainsUnitParallelBatchingLateJobsDec, bitDecode_bitEncode, hw]

example : chainsUnitParallelBatchingLateJobsDec [true] = false := by
  have h : bitDecode (α := ChainsUnitParallelBatchingLateJobsInstance) [true] = none := rfl
  simp [chainsUnitParallelBatchingLateJobsDec, h]

end ChainsUnitParallelBatchingLateJobsChainsUnitParallelBatchingLateJobsMemNP
end CSLibExtTest.Complexity.NPComplete
