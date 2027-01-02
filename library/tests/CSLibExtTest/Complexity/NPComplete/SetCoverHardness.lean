/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.SetCoverHardness
import CSLibExt.Complexity.NPComplete.SetCoverMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.CliqueComplete

/-! # VERTEX COVER reduces to SET COVER: preserved answers and NP-completeness -/

namespace CSLibExtTest.Complexity.NPComplete.SetCoverHardness

open Cslib.Complexity Cslib.Complexity.Karp MetaMathlibExt.Complexity.NPComplete.SetCover

-- One map sends a graph with a single edge to a yes-instance when the cover may use both
-- vertices, and to no-instances when the cover must be empty or larger than the graph; malformed
-- input also goes to a no-instance.
example : ∃ f : List Bool → List Bool, IsPolyTime f ∧
    setCoverDec (f (encodeKG 2 2 [true])) = true ∧
    setCoverDec (f (encodeKG 0 2 [true])) = false ∧
    setCoverDec (f (encodeKG 3 2 [true])) = false ∧ setCoverDec (f []) = false := by
  obtain ⟨f, hf, h⟩ := vertexCoverDec_polyManyOneRed_setCover
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · rw [← h, vertexCoverDec, kgDec_encodeKG_eq_true]
    exact ⟨by decide, Finset.univ, by simp, fun v _ _ => Or.inl (by simp)⟩
  · rw [← h, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨-, s, hs, hc⟩
    have hadj : (toGraph 2 [true]).Adj 0 1 := ⟨by decide, by decide⟩
    rw [Finset.card_eq_zero] at hs
    subst hs
    simpa using hc hadj
  · rw [← h, Bool.eq_false_iff, ne_eq, vertexCoverDec, kgDec_encodeKG_eq_true]
    rintro ⟨-, s, hs, -⟩
    have := s.card_le_univ
    simp only [Fintype.card_fin] at this
    omega
  · rw [← h]
    exact kgDec_of_decodeKG_eq_none rfl

-- SET COVER is NP-hard, and with its membership in NP, NP-complete.
example : NPHard setCoverDec :=
  NPHard.of_polyManyOneRed vertexCoverDec_npHard vertexCoverDec_polyManyOneRed_setCover

example : NPComplete setCoverDec :=
  NPComplete.mk setCover_mem_NP
    (NPHard.of_polyManyOneRed vertexCoverDec_npHard vertexCoverDec_polyManyOneRed_setCover)

end CSLibExtTest.Complexity.NPComplete.SetCoverHardness
