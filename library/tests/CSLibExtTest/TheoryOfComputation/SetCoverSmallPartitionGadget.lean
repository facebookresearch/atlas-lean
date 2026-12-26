/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.SetCoverSmallPartitionGadget

/-!
# Tests for small Set Cover partition gadgets

Concrete instances check a mixed signed request on seven labels, the minimum positive
threshold on eight labels, and a threshold exceeding the number of labels on three labels.
The empty label type also has a nonempty universe.
-/

namespace CSLibExtTest.TheoryOfComputation.SetCoverSmallPartitionGadget

private theorem mixed_request :
    ∃ (U : Type) (_ : Fintype U) (side : Fin 7 → Set U),
      Fintype.card U ≤ 36 ∧ side 0 ∪ (side 1)ᶜ ≠ Set.univ := by
  classical
  obtain ⟨U, hU, side, hsep, hcard⟩ :=
    Cslib.SetCoverSmallPartitionGadgetWanted.small_partition_gadget_exists (Fin 7) 2 (by decide)
  let := hU
  refine ⟨U, hU, side, ?_, ?_⟩
  · have hbound : 2 ^ 2 * (2 * Nat.clog 2 (2 * Fintype.card (Fin 7) + 1) + 1) = 36 :=
      by decide
    simpa only [hbound] using hcard
  · have h := (Cslib.Algorithms.Approximation.separatesUpTo_iff_no_cover side 2).mp hsep
      {0} {1} (by decide) (by decide)
    simpa using h

private theorem minimum_threshold :
    ∃ (U : Type) (_ : Fintype U) (side : Fin 8 → Set U),
      Fintype.card U ≤ 12 ∧ ∀ b, (side b).Nonempty ∧ (side b)ᶜ.Nonempty := by
  classical
  obtain ⟨U, hU, side, hsep, hcard⟩ :=
    Cslib.SetCoverSmallPartitionGadgetWanted.small_partition_gadget_exists (Fin 8) 1 (by decide)
  let := hU
  refine ⟨U, hU, side, ?_, fun b => ?_⟩
  · have hbound : 2 ^ 1 * (1 * Nat.clog 2 (2 * Fintype.card (Fin 8) + 1) + 1) = 12 :=
      by decide
    simpa only [hbound] using hcard
  · have h := (Cslib.Algorithms.Approximation.separatesUpTo_iff_no_cover side 1).mp hsep
    have hpos := h ∅ {b} (by simp) (by simp)
    have hneg := h {b} ∅ (by simp) (by simp)
    constructor
    · apply Set.ne_empty_iff_nonempty.mp
      intro he
      apply hpos
      simp [he]
    · apply Set.ne_empty_iff_nonempty.mp
      intro he
      have hb : side b = Set.univ := by
        simpa only [he, Set.compl_empty] using (compl_compl (side b)).symm
      apply hneg
      simp [hb]

private theorem above_label_count :
    ∃ (U : Type) (_ : Fintype U) (side : Fin 3 → Set U),
      Fintype.card U ≤ 512 ∧ ∀ P Q : Finset (Fin 3), Disjoint P Q →
        (⋃ b ∈ P, side b) ∪ (⋃ b ∈ Q, (side b)ᶜ) ≠ Set.univ := by
  classical
  obtain ⟨U, hU, side, hsep, hcard⟩ :=
    Cslib.SetCoverSmallPartitionGadgetWanted.small_partition_gadget_exists (Fin 3) 5 (by decide)
  let := hU
  refine ⟨U, hU, side, ?_, fun P Q hd => ?_⟩
  · have hbound : 2 ^ 5 * (5 * Nat.clog 2 (2 * Fintype.card (Fin 3) + 1) + 1) = 512 :=
      by decide
    simpa only [hbound] using hcard
  · have hc : P.card + Q.card ≤ 3 := by
      rw [← Finset.card_union_of_disjoint hd]
      exact Finset.card_le_univ _
    exact (Cslib.Algorithms.Approximation.separatesUpTo_iff_no_cover side 5).mp hsep
      P Q hd (by omega)

private theorem empty_labels :
    ∃ (U : Type) (_ : Fintype U), Fintype.card U ≤ 2 ∧ Nonempty U := by
  classical
  obtain ⟨U, hU, side, hsep, hcard⟩ :=
    Cslib.SetCoverSmallPartitionGadgetWanted.small_partition_gadget_exists (Fin 0) 1 (by decide)
  let := hU
  refine ⟨U, hU, ?_, ?_⟩
  · have hbound : 2 ^ 1 * (1 * Nat.clog 2 (2 * Fintype.card (Fin 0) + 1) + 1) = 2 :=
      by decide
    simpa only [hbound] using hcard
  · have h := (Cslib.Algorithms.Approximation.separatesUpTo_iff_no_cover side 1).mp hsep
      ∅ ∅ (by simp) (by simp)
    by_contra hn
    apply h
    ext u
    exact (hn ⟨u⟩).elim

end CSLibExtTest.TheoryOfComputation.SetCoverSmallPartitionGadget
