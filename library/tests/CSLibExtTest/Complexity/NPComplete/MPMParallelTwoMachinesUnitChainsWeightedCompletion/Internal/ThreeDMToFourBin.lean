/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ThreeDMToFourBin

/-!
Smoke tests for Stage 2 of the combinatorial reduction (`3-DIMENSIONAL MATCHING` to
`ExactFourBin`):
- yes-instance (`q = 1, cut = 0`, three copies of `(0, 0, 0)`);
- no-instance (`q = 2, cut = 2`, four even-parity triples on `{0, 1}^3`).
-/

namespace CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ThreeDMToFourBin

open MetaMathlibExt.Complexity.NPComplete
open MetaMathlibExt.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal

-- Stage 2 yes-instance: `q = 1, cut = 0`, three copies of `(0, 0, 0)`.
example : ExactFourBin 3 (binTarget 1) (fourBinItems 1 0 [(0, 0, 0), (0, 0, 0), (0, 0, 0)]) := by
  refine (threeDM_iff_exactFourBin 1 0 [(0, 0, 0), (0, 0, 0), (0, 0, 0)]
    (by decide) (by simp [ThreeDimensionalMatching.WellFormed])
    (by decide) (by decide) (by decide)).1 ?_
  refine ⟨[(0, 0, 0)], List.Sublist.cons_cons _ (List.nil_sublist _), rfl, ?_, ?_, ?_⟩
  · intro a ha; have : a = 0 := by omega
    subst this; exact ⟨(0, 0, 0), ⟨by simp, rfl⟩, fun t ⟨ht, _⟩ => by simpa using ht⟩
  · intro b hb; have : b = 0 := by omega
    subst this; exact ⟨(0, 0, 0), ⟨by simp, rfl⟩, fun t ⟨ht, _⟩ => by simpa using ht⟩
  · intro c hc; have : c = 0 := by omega
    subst this; exact ⟨(0, 0, 0), ⟨by simp, rfl⟩, fun t ⟨ht, _⟩ => by simpa using ht⟩

-- Stage 2 no-instance: `q = 2, cut = 2`, four even-parity triples on `{0, 1}^3`.
private def evenTriples : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 0), (0, 1, 1), (1, 0, 1)]

example : ¬ ExactFourBin 4 (binTarget 2) (fourBinItems 2 2 evenTriples) := by
  change ¬ ExactFourBin evenTriples.length (binTarget 2) (fourBinItems 2 2 evenTriples)
  rw [← threeDM_iff_exactFourBin 2 2 evenTriples
    (by decide) (by simp [ThreeDimensionalMatching.WellFormed, evenTriples])
    (by decide) (by decide) (by decide)]
  rintro ⟨m, hsub, hlen, h1, h2, h3⟩
  obtain ⟨t0, ⟨ht0, ht0x⟩, _⟩ := h1 0 (by omega)
  obtain ⟨t1, ⟨ht1, ht1x⟩, _⟩ := h1 1 (by omega)
  have hne : t0 ≠ t1 := fun h => by rw [h] at ht0x; omega
  have ht0m : t0 ∈ evenTriples := hsub.subset ht0
  have ht1m : t1 ∈ evenTriples := hsub.subset ht1
  have hmem : ∀ t ∈ m, t = t0 ∨ t = t1 := by
    intro t ht
    have hlt : t.1 < 2 := by
      have := hsub.subset ht
      simp only [evenTriples, List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl | rfl | rfl <;> omega
    by_cases h0 : t.1 = 0
    · obtain ⟨u, _, hu⟩ := h1 0 (by omega)
      exact Or.inl ((hu t ⟨ht, h0⟩).trans (hu t0 ⟨ht0, ht0x⟩).symm)
    · have h1' : t.1 = 1 := by omega
      obtain ⟨u, _, hu⟩ := h1 1 (by omega)
      exact Or.inr ((hu t ⟨ht, h1'⟩).trans (hu t1 ⟨ht1, ht1x⟩).symm)
  obtain ⟨tz, ⟨htz, htz1⟩, _⟩ := h3 1 (by omega)
  obtain ⟨ty, ⟨hty, hty1⟩, _⟩ := h2 1 (by omega)
  simp only [evenTriples, List.mem_cons, List.not_mem_nil, or_false] at ht0m ht1m
  rcases ht0m with rfl | rfl | rfl | rfl
  · rcases ht1m with rfl | rfl | rfl | rfl
    · simp at ht1x
    · rcases hmem tz htz with rfl | rfl <;> simp at htz1
    · simp at ht1x
    · obtain ⟨u, _, hu⟩ := h2 0 (by omega)
      exact hne ((hu (0, 0, 0) ⟨ht0, rfl⟩).trans (hu (1, 0, 1) ⟨ht1, rfl⟩).symm)
  · simp at ht0x
  · rcases ht1m with rfl | rfl | rfl | rfl
    · simp at ht1x
    · obtain ⟨u, _, hu⟩ := h2 1 (by omega)
      exact hne ((hu (0, 1, 1) ⟨ht0, rfl⟩).trans (hu (1, 1, 0) ⟨ht1, rfl⟩).symm)
    · simp at ht1x
    · obtain ⟨u, _, hu⟩ := h3 1 (by omega)
      exact hne ((hu (0, 1, 1) ⟨ht0, rfl⟩).trans (hu (1, 0, 1) ⟨ht1, rfl⟩).symm)
  · simp at ht0x

end CSLibExtTest.Complexity.NPComplete.MPMParallelTwoMachinesUnitChainsWeightedCompletion.Internal.ThreeDMToFourBin
