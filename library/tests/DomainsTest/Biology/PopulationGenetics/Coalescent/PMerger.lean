/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.PMerger

/-!
# Tests for p-mergers of a partition of a finite sample

Boundary checks of `mergerAlong`: the empty sample, a set with a single number, and the set of all
natural numbers; the numbers of the blocks; the probability-measure instance of `pMerger`; and the
law of a `p`-merger at `p = 0` and at `p = 1`.
-/

namespace MathlibExtTest.Biology.PopulationGenetics.Coalescent.PMerger

open Finset MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent (SamplePartition)
open MathlibExt.Biology.PopulationGenetics.Coalescent.PMerger

/-- For the empty sample (`n = 0`), the merger of a partition `π` along any set `S` of natural
numbers is `π`. -/
example (π : SamplePartition 0) (S : Set ℕ) : mergerAlong π S = π := by
  apply mergerAlong_of_card_lt_two
  have h : π.parts = ∅ := Finset.eq_empty_of_forall_notMem fun B hB =>
    (π.nonempty_of_mem_parts hB).ne_empty (Finset.eq_empty_of_isEmpty B)
  have := Finset.card_le_card (blocksAlong_subset π S)
  rw [h, Finset.card_empty] at this
  omega

/-- For every partition `π` of the sample and every natural number `j`, the merger of `π` along
`{j}` is `π`. -/
example {n : ℕ} (π : SamplePartition n) (j : ℕ) : mergerAlong π {j} = π := by
  classical
  apply mergerAlong_of_card_lt_two
  rw [card_blocksAlong]
  have : #{i ∈ Icc 1 #π.parts | i ∈ ({j} : Set ℕ)} ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb => by
      rw [Finset.mem_filter, Set.mem_singleton_iff] at ha hb
      rw [ha.2, hb.2]
  omega

/-- For a partition `π` of the sample with at least two blocks, the merger of `π` along the set of
all natural numbers has exactly one block. -/
example {n : ℕ} (π : SamplePartition n) (h : 2 ≤ #π.parts) :
    #(mergerAlong π Set.univ).parts = 1 := by
  have hall : blocksAlong π Set.univ = π.parts := by
    ext B
    rw [mem_blocksAlong]
    exact ⟨fun h => h.1, fun h => ⟨h, Set.mem_univ _⟩⟩
  have hcard : #(blocksAlong π Set.univ) = #π.parts := by rw [hall]
  have h2 : 2 ≤ #(blocksAlong π Set.univ) := by omega
  rw [mergerAlong_of_two_le h2]
  have := Finpartition.card_mergeParts (blocksAlong_subset π Set.univ)
    (Finset.card_pos.1 (by omega)) h2
  omega

/-- Every block of a partition `π` of the sample has a number among `1, …, b`, where `b` is the
number of blocks. -/
example {n : ℕ} (π : SamplePartition n) {B : Finset (Fin n)} (hB : B ∈ π.parts) :
    blockIndex π B ∈ Icc 1 #π.parts :=
  image_blockIndex π ▸ Finset.mem_image_of_mem _ hB

/-- For every `p ∈ [0, 1]`, the law of a `p`-merger of a partition of the sample is a probability
measure. -/
example {n : ℕ} (π : SamplePartition n) (p : unitInterval) : IsProbabilityMeasure (pMerger π p) :=
  inferInstance

/-- For `p = 0`, the law of a `p`-merger of a partition `π` of the sample is the Dirac measure at
`π`. -/
example {n : ℕ} (π : SamplePartition n) : pMerger π 0 = Measure.dirac π := by
  rw [pMerger_eq_map, ProbabilityTheory.setBernoulli_zero,
    Measure.map_dirac' (measurable_mergerAlong π)]
  have h : blocksAlong π ∅ = ∅ :=
    Finset.eq_empty_of_forall_notMem fun B hB => (mem_blocksAlong.1 hB).2
  rw [mergerAlong_of_card_lt_two (by rw [h, Finset.card_empty]; omega)]

/-- For `p = 1`, the law of a `p`-merger of a partition `π` of the sample is the Dirac measure at
the merger of `π` along the set of positive integers. -/
example {n : ℕ} (π : SamplePartition n) :
    pMerger π 1 = Measure.dirac (mergerAlong π (Set.Ici 1)) := by
  rw [pMerger_eq_map, ProbabilityTheory.setBernoulli_one,
    Measure.map_dirac' (measurable_mergerAlong π)]

/-- For `p = 1` and a partition `π` of the sample with at least two blocks, the law of a `p`-merger
of `π` is the Dirac measure at a partition with exactly one block. -/
example {n : ℕ} (π : SamplePartition n) (h : 2 ≤ #π.parts) :
    ∃ ρ : SamplePartition n, #ρ.parts = 1 ∧ pMerger π 1 = Measure.dirac ρ := by
  have hall : blocksAlong π (Set.Ici 1) = π.parts := by
    ext B
    rw [mem_blocksAlong]
    refine ⟨fun h => h.1, fun hB => ⟨hB, ?_⟩⟩
    have := Finset.mem_Icc.1 (image_blockIndex π ▸ Finset.mem_image_of_mem (blockIndex π) hB)
    exact this.1
  have h2 : 2 ≤ #(blocksAlong π (Set.Ici 1)) := by rw [hall]; exact h
  refine ⟨mergerAlong π (Set.Ici 1), ?_, ?_⟩
  · rw [mergerAlong_of_two_le h2]
    have hcard : #(blocksAlong π (Set.Ici 1)) = #π.parts := by rw [hall]
    have := Finpartition.card_mergeParts (blocksAlong_subset π (Set.Ici 1))
      (Finset.card_pos.1 (by omega)) h2
    omega
  · rw [pMerger_eq_map, ProbabilityTheory.setBernoulli_one,
      Measure.map_dirac' (measurable_mergerAlong π)]

end MathlibExtTest.Biology.PopulationGenetics.Coalescent.PMerger
