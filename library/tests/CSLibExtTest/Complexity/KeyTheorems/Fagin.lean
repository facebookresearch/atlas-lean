/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.KeyTheorems.Fagin

open MetaMathlibExt.ComplexityTheory

namespace MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests

/-- The statement of Fagin's theorem, exactly as it was wanted. -/
example : ∀ K : Set FaginGraph, faginIsoClosed K →
    (faginEncodings K ∈ MetaMathlibExt.ComplexityTheory.NP ↔ faginESODefinable K) :=
  fagin

/-- The empty class is defined by a false sentence. -/
private theorem empty_definable : faginESODefinable (∅ : Set FaginGraph) :=
  ⟨0, NFO.toFO [] NFO.ff, false, fun G _ => by
    split_ifs with h
    · rw [NFO.faginESOSat_toFO]; simp
    · simp⟩

/-- The class of all graphs is defined by a true sentence. -/
private theorem univ_definable : faginESODefinable (Set.univ : Set FaginGraph) :=
  ⟨0, NFO.toFO [] NFO.tt, true, fun G _ => by
    split_ifs with h
    · rw [NFO.faginESOSat_toFO]; simp
    · simp⟩

-- The easy direction turns both definitions into NP memberships.
example : faginEncodings (∅ : Set FaginGraph) ∈ NP :=
  (fagin ∅ (fun _ h => absurd h (Set.notMem_empty _))).2 empty_definable

example : faginEncodings (Set.univ : Set FaginGraph) ∈ NP :=
  (fagin Set.univ (fun _ _ _ _ => Set.mem_univ _)).2 univ_definable

end MetaMathlibExt.Complexity.KeyTheorems.Fagin.Tests
