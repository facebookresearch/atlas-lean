/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingUnitHardness
import CSLibExt.Computability.Complexity.Consequences

/-!
# Tests for hardness of unit-label restricted matching
-/

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity

-- The matcher need only produce a compatible path, not a cost or edited labels.
example (A : CompatibilityInstance ℕ → List ℕ) (hA : IsPolyTime A)
    (h : ∀ i, HasUnitLabels i → IsCompatibleInstance i →
      ∃ p, A i = p.map Fin.val ∧
        IsCompatible (instanceGraph i) (instanceLabel i) i.2.2.2 p) : P = NP := by
  refine Set.Subset.antisymm P_subset_NP
    (np_subset_p_of_unitRestrictedMatchingAlgorithm A hA ?_)
  intro i hu hi
  obtain ⟨p, he, hp⟩ := h i hu hi
  exact ⟨p, he, isCompatible_iff_exists_isRestrictedApproxMatching.mp hp⟩

-- A single isolated vertex with unit label `[1]` matches query `[0]` using one label edit.
example : ∃ k, IsRestrictedApproxMatching (G := (⟨fun _ _ => False⟩ : Digraph (Fin 1)))
    (fun _ => [1]) (List.range 1) [0] k := by
  refine isCompatible_iff_exists_isRestrictedApproxMatching.mp ?_
  exact ⟨by simp [IsPath], fun _ => [0], fun _ => rfl, rfl⟩

-- Even a loop cannot spell `[0, 1]` by visiting its single vertex twice.
example (G : Digraph (Fin 1)) :
    ¬ HasCompatiblePath G (fun _ => [0]) (List.range 2) := by
  rw [hasCompatiblePath_iff_exists_nodup_of_length_one (fun _ => rfl) List.nodup_range]
  rintro ⟨p, _, hd, hl⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  simp [Subsingleton.elim a b] at hd
