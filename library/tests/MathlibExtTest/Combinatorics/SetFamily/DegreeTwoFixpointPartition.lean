/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SetFamily.DegreeTwoFixpointPartition
import Mathlib.Data.Fintype.Fin

/-! # Tests for the fixpoint partition of a set system of degree at most two -/

open Finset _root_.SetFamily

namespace MathlibExtTest.Combinatorics.SetFamily.DegreeTwoFixpointPartition

-- With no elements, the third part of any fixpoint partition is empty.
example {α β : Type*} [DecidableEq α] [DecidableEq β] {T : α → Finset β} {Ui U1 U2 U3 : Finset α}
    {E1 E2 E3 : Finset β} (h : IsFixpointPartition T Ui ∅ U1 U2 U3 E1 E2 E3) : U3 = ∅ := by
  have hE3 : E3 = ∅ := subset_empty.mp (h.union_E ▸ subset_union_right)
  have h3 := h.card_U3_le
  rw [hE3, card_empty] at h3
  exact card_eq_zero.mp (Nat.le_zero.mp h3)

-- Two vertices joined by three parallel edges: the theorem applies, and the partition it gives
-- has a nonempty third part, since `E₂` cannot hold three edges for two vertices.
example : ∃ U1 U2 U3 : Finset (Fin 2), ∃ E1 E2 E3 : Finset (Fin 3),
    IsFixpointPartition (fun _ => univ) univ univ U1 U2 U3 E1 E2 E3 ∧ U3.Nonempty := by
  obtain ⟨U1, U2, U3, E1, E2, E3, h⟩ :=
    exists_fixpoint_partition (fun _ : Fin 2 => (univ : Finset (Fin 3))) univ univ (by decide)
  refine ⟨U1, U2, U3, E1, E2, E3, h, ?_⟩
  by_contra hU3
  rw [not_nonempty_iff_eq_empty] at hU3
  subst hU3
  have hU : U1 ∪ U2 = univ := by simpa using h.union_U
  have hE13 : E1 ∪ E3 = ∅ := by
    simpa using h.inter_eq_empty 0 (hU ▸ mem_univ _)
  obtain ⟨hE1, hE3⟩ := union_eq_empty.mp hE13
  subst hE1 hE3
  have hE2 : E2 = univ := by simpa using h.union_E
  have h2 := h.card_E2_le
  rw [hE2, card_univ, Fintype.card_fin] at h2
  have := card_le_univ U2
  rw [Fintype.card_fin] at this
  omega

end MathlibExtTest.Combinatorics.SetFamily.DegreeTwoFixpointPartition
