/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Coalescent.PartitionCoalescent
public import MathlibExt.Combinatorics.Finpartition.MultiMerge
public import Mathlib.Probability.Distributions.SetBernoulli

/-!
# p-mergers of a partition of a finite sample

The blocks of a partition `π` of the sample `{0, …, n - 1}` are numbered `1, …, b` by increasing
least element (`blockIndex`). For a set `S` of natural numbers, the merger of `π`
along `S` (`mergerAlong`) is the partition obtained from `π` by merging into one block the blocks
whose numbers lie in `S` when there are at least two of them, and `π` otherwise. For `p ∈ [0, 1]`,
`pMerger` is the law of a `p`-merger of `π`, the merger of `π` along a random set of positive
integers with the Bernoulli subset measure of parameter `p` (`ProbabilityTheory.setBernoulli` on
`Set.Ici 1`).

## Main definitions

* `blockIndex`: the number of a block of a partition, by increasing least element.
* `blocksAlong`: the blocks of a partition whose numbers lie in a set.
* `mergerAlong`: the merger of a partition along a set of block numbers.
* `pMerger`: the law of a `p`-merger of a partition, a measure on the partitions of the sample.

## Main results

* `blockIndex_injOn`, `image_blockIndex`: the numbers of the blocks are `1, …, b`, a different
  number for each block.
* `card_blocksAlong`: the count of blocks whose numbers lie in `S` equals the count of elements of
  `S` among `1, …, b`.
* `mergerAlong_of_two_le`, `mergerAlong_of_card_lt_two`: the two cases of `mergerAlong`.
* `measurable_mergerAlong`: the merger along `S` depends measurably on `S`.
* `isProbabilityMeasure_pMerger`: the law of a `p`-merger is a probability measure.

## References

* [N. Berestycki, *Recent Progress in Coalescent Theory*][berestycki2009coalescentv1]
-/

public noncomputable section

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Biology.PopulationGenetics.Coalescent.PartitionCoalescent (SamplePartition)

namespace MathlibExt.Biology.PopulationGenetics.Coalescent.PMerger

variable {n : ℕ}

/-- **Numbering of the blocks of a partition.** For a partition `π` of the sample
`{0, …, n - 1}` and a finite set `B` of genes, `blockIndex π B` is `1` plus the count of those
blocks of `π` whose least element is below the least element of `B` (least elements taken in
`WithTop (Fin n)`, as `Finset.min` does). On the blocks of `π` it takes each of the values
`1, …, b` exactly once, where `b = #π.parts` (`blockIndex_injOn`, `image_blockIndex`): it numbers
the blocks by increasing least element.

Source: [N. Berestycki, *Recent Progress in Coalescent Theory* (Section 1.1, p. 7: the listing of
the blocks of a partition by increasing least element)][berestycki2009coalescentv1]. -/
def blockIndex (π : SamplePartition n) (B : Finset (Fin n)) : ℕ :=
  #{C ∈ π.parts | C.min < B.min} + 1

/-- Two different blocks of a partition `π` of the sample have different least elements. -/
theorem min_ne_min_of_ne {π : SamplePartition n} {B C : Finset (Fin n)} (hB : B ∈ π.parts)
    (hC : C ∈ π.parts) (hBC : B ≠ C) : B.min ≠ C.min := by
  intro h
  have hBne := π.nonempty_of_mem_parts hB
  have hCne := π.nonempty_of_mem_parts hC
  have hx : B.min' hBne = C.min' hCne := by
    apply WithTop.coe_injective
    rw [Finset.coe_min', Finset.coe_min', h]
  exact Finset.disjoint_left.1 (π.disjoint hB hC hBC) (B.min'_mem hBne) (hx ▸ C.min'_mem hCne)

/-- For a block `B` of a partition `π` of the sample and a finite set `C` of genes whose least
element is larger than that of `B`, the number of `B` is smaller than `blockIndex π C`. -/
theorem blockIndex_lt_blockIndex {π : SamplePartition n} {B C : Finset (Fin n)}
    (hB : B ∈ π.parts) (h : B.min < C.min) : blockIndex π B < blockIndex π C := by
  unfold blockIndex
  have hsub : {D ∈ π.parts | D.min < B.min} ⊂ {D ∈ π.parts | D.min < C.min} := by
    refine (Finset.ssubset_iff_of_subset fun D hD => ?_).2 ⟨B, ?_, ?_⟩
    · rw [Finset.mem_filter] at hD ⊢
      exact ⟨hD.1, hD.2.trans h⟩
    · exact Finset.mem_filter.2 ⟨hB, h⟩
    · simp
  have := Finset.card_lt_card hsub
  omega

/-- Different blocks of a partition `π` of the sample have different numbers. -/
theorem blockIndex_injOn (π : SamplePartition n) : Set.InjOn (blockIndex π) π.parts := by
  intro B hB C hC h
  by_contra hBC
  rcases lt_trichotomy B.min C.min with hlt | heq | hgt
  · exact (blockIndex_lt_blockIndex (Finset.mem_coe.1 hB) hlt).ne h
  · exact min_ne_min_of_ne (Finset.mem_coe.1 hB) (Finset.mem_coe.1 hC) hBC heq
  · exact (blockIndex_lt_blockIndex (Finset.mem_coe.1 hC) hgt).ne' h

/-- The numbers of the blocks of a partition `π` of the sample are exactly `1, …, b`, where
`b = #π.parts`. -/
theorem image_blockIndex (π : SamplePartition n) :
    π.parts.image (blockIndex π) = Icc 1 #π.parts := by
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.1 hi
    rw [Finset.mem_Icc]
    refine ⟨by unfold blockIndex; omega, ?_⟩
    have hsub : {C ∈ π.parts | C.min < B.min} ⊆ π.parts.erase B := by
      intro C hC
      rw [Finset.mem_filter] at hC
      exact Finset.mem_erase.2 ⟨fun hCB => by rw [hCB] at hC; exact lt_irrefl _ hC.2, hC.1⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hB] at h1
    have h0 : 0 < #π.parts := Finset.card_pos.2 ⟨B, hB⟩
    unfold blockIndex
    omega
  · rw [Finset.card_image_of_injOn (blockIndex_injOn π), Nat.card_Icc]
    omega

/-- **Blocks with numbers in a set.** For a partition `π` of the sample and a set `S` of natural
numbers, the blocks of `π` whose numbers (`blockIndex`) lie in `S`. -/
def blocksAlong (π : SamplePartition n) (S : Set ℕ) : Finset (Finset (Fin n)) := by
  classical exact {B ∈ π.parts | blockIndex π B ∈ S}

/-- A finite set of genes lies in `blocksAlong π S` exactly when it is a block of `π` whose number
lies in `S`. -/
theorem mem_blocksAlong {π : SamplePartition n} {S : Set ℕ} {B : Finset (Fin n)} :
    B ∈ blocksAlong π S ↔ B ∈ π.parts ∧ blockIndex π B ∈ S := by
  classical
  simp only [blocksAlong, Finset.mem_filter]

/-- The blocks of `π` whose numbers lie in `S` are blocks of `π`. -/
theorem blocksAlong_subset (π : SamplePartition n) (S : Set ℕ) : blocksAlong π S ⊆ π.parts :=
  fun _ hB => (mem_blocksAlong.1 hB).1

/-- For a partition `π` of the sample, the count of blocks whose numbers lie in `S` equals the
count of elements of `S` among `1, …, b`, where `b = #π.parts`. -/
theorem card_blocksAlong (π : SamplePartition n) (S : Set ℕ) [DecidablePred (· ∈ S)] :
    #(blocksAlong π S) = #{i ∈ Icc 1 #π.parts | i ∈ S} := by
  rw [← image_blockIndex π, Finset.filter_image, Finset.card_image_of_injOn
    ((blockIndex_injOn π).mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  congr 1
  ext B
  rw [mem_blocksAlong, Finset.mem_filter]

/-- **Merger of a partition along a set.** For a partition `π` of the sample `{0, …, n - 1}` and a
set `S` of natural numbers: if at least two blocks of `π` have their numbers (`blockIndex`) in
`S`, which happens exactly when `S` contains at least two of the numbers `1, …, b` of the blocks
(`card_blocksAlong`), the merger of `π` along `S` is the partition obtained from `π` by merging
these blocks into one block (`Finpartition.mergeParts`), every other block being kept; otherwise
it is `π` itself.

Source: [N. Berestycki, *Recent Progress in Coalescent Theory* (Section 3.1.3: the operation `⋆`
defined after (54), p. 67, applied with the partition of the positive integers into singletons,
except that the positive elements of `S`, when there are at least two, form one block; and the
description after Definition 3.3, pp. 68–69)][berestycki2009coalescentv1]. -/
def mergerAlong (π : SamplePartition n) (S : Set ℕ) : SamplePartition n :=
  if h : 2 ≤ #(blocksAlong π S) then
    π.mergeParts (blocksAlong π S) (blocksAlong_subset π S) (Finset.card_pos.1 (by omega))
  else π

/-- If at least two blocks of `π` have their numbers in `S`, the merger of `π` along `S` merges
them into one block. -/
theorem mergerAlong_of_two_le {π : SamplePartition n} {S : Set ℕ} (h : 2 ≤ #(blocksAlong π S)) :
    mergerAlong π S =
      π.mergeParts (blocksAlong π S) (blocksAlong_subset π S) (Finset.card_pos.1 (by omega)) := by
  simp only [mergerAlong, h, dite_true]

/-- If at most one block of `π` has its number in `S`, the merger of `π` along `S` is `π`. -/
theorem mergerAlong_of_card_lt_two {π : SamplePartition n} {S : Set ℕ}
    (h : #(blocksAlong π S) < 2) : mergerAlong π S = π := by
  have h' : ¬2 ≤ #(blocksAlong π S) := by omega
  simp only [mergerAlong, h', dite_false]

private theorem blocksAlong_inter (π : SamplePartition n) (S : Set ℕ) :
    blocksAlong π (S ∩ ↑(π.parts.image (blockIndex π))) = blocksAlong π S := by
  ext B
  rw [mem_blocksAlong, mem_blocksAlong, Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image]
  exact ⟨fun ⟨hB, h, _⟩ => ⟨hB, h⟩, fun ⟨hB, h⟩ => ⟨hB, h, B, hB, rfl⟩⟩

private theorem mergerAlong_inter (π : SamplePartition n) (S : Set ℕ) :
    mergerAlong π (S ∩ ↑(π.parts.image (blockIndex π))) = mergerAlong π S := by
  unfold mergerAlong
  simp only [blocksAlong_inter]

/-- The merger of a partition `π` of the sample along `S` is a measurable function of the set `S`
of natural numbers, for the measurable structure of `Set ℕ` generated by the events `i ∈ S`. -/
theorem measurable_mergerAlong (π : SamplePartition n) : Measurable (mergerAlong π) := by
  classical
  have hfac : mergerAlong π =
      (fun σ : (π.parts.image (blockIndex π)) → Prop =>
        mergerAlong π {j | ∃ h : j ∈ π.parts.image (blockIndex π), σ ⟨j, h⟩}) ∘
        (fun S i => (i : ℕ) ∈ S) := by
    funext S
    rw [Function.comp_apply, ← mergerAlong_inter π S]
    congr 1
    ext j
    exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
  rw [hfac]
  exact (measurable_of_countable _).comp (measurable_pi_iff.2 fun i => measurable_set_mem _)

/-- **p-merger of a partition of a finite sample.** Let `π` be a partition of the sample
`{0, …, n - 1}`, with blocks numbered `1, …, b` by increasing least element (`blockIndex`), and
let `p ∈ [0, 1]`. `pMerger π p` is the law of a `p`-merger of `π`: the law of the merger of `π`
along `S` (`mergerAlong`) when the random set `S` of positive integers has the Bernoulli subset
measure of parameter `p` (`ProbabilityTheory.setBernoulli` on `Set.Ici 1`), under which each
positive integer belongs to `S` independently with probability `p`. In words, each block takes part
independently with probability `p`, and the blocks that take part merge into one block. The
merger along `S` depends measurably on `S` (`measurable_mergerAlong`), and the law of a `p`-merger
is a probability measure on the partitions of the sample (`isProbabilityMeasure_pMerger`).

Source: [N. Berestycki, *Recent Progress in Coalescent Theory* (Section 3.1.3: Definition 3.3, with
the random partition `κ_p` defined before it, p. 68, and the description after it,
pp. 68–69)][berestycki2009coalescentv1], for `0 < p < 1`; the cases `p = 0` and `p = 1` are
included as on the ATLAS roadmap page *p-merger of a partition of a finite sample*. -/
def pMerger (π : SamplePartition n) (p : unitInterval) : Measure (SamplePartition n) :=
  (setBernoulli (Set.Ici 1 : Set ℕ) p).map (mergerAlong π)

/-- The law of a `p`-merger of `π` is the image of the Bernoulli subset measure of parameter `p` on
the positive integers under the merger of `π` along a set. -/
theorem pMerger_eq_map (π : SamplePartition n) (p : unitInterval) :
    pMerger π p = (setBernoulli (Set.Ici 1 : Set ℕ) p).map (mergerAlong π) := by
  rw [pMerger]

/-- The law of a `p`-merger of a partition of the sample is a probability measure on the
partitions of the sample. This is Mathlib's instance for the image of a probability measure, which
holds for every map; that the image is the law of the merger uses `measurable_mergerAlong`. -/
instance isProbabilityMeasure_pMerger (π : SamplePartition n) (p : unitInterval) :
    IsProbabilityMeasure (pMerger π p) := by
  rw [pMerger_eq_map]
  infer_instance

end MathlibExt.Biology.PopulationGenetics.Coalescent.PMerger
