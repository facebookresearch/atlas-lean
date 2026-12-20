/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.StringToGraphMatchingBinaryHardness
import CSLibExt.Computability.Complexity.Consequences

/-!
# Tests for hardness of binary restricted matching
-/

open Domains.Biology.ComputationalBiology.StringToGraphMatching
open WantedExt.Biology.ComputationalBiology.StringToGraphMatchingWanted
open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity

-- The matcher need only produce a compatible path, not a cost or edited labels.
example (A : CompatibilityInstance Bool → List ℕ) (hA : IsPolyTime A)
    (h : ∀ i, IsCompatibleInstance i → ∃ p, A i = p.map Fin.val ∧
      IsCompatible (instanceGraph i) (instanceLabel i) i.2.2.2 p) : P = NP := by
  refine Set.Subset.antisymm P_subset_NP
    (np_subset_p_of_binaryRestrictedMatchingAlgorithm A hA ?_)
  intro i hi
  obtain ⟨p, he, hp⟩ := h i hi
  exact ⟨p, he, isCompatible_iff_exists_isRestrictedApproxMatching.mp hp⟩

-- At block width one, the path on a single isolated vertex is feasible after a label edit.
example : ∃ k, IsRestrictedApproxMatching (G := (⟨fun _ _ => False⟩ : Digraph (Fin 1)))
    (fun _ => [false]) (binaryQuery 1) [0] k := by
  refine isCompatible_iff_exists_isRestrictedApproxMatching.mp ?_
  exact ⟨by simp [IsPath], fun _ => [true], fun _ => rfl, rfl⟩

-- Even a loop cannot spell two distinct blocks by revisiting the only vertex.
example (G : Digraph (Fin 1)) :
    ¬ HasCompatiblePath G (fun _ => List.replicate 2 false) (binaryQuery 2) := by
  rw [hasCompatiblePath_binaryQuery_iff]
  rintro ⟨p, _, hd, hl⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hl
  simp [Subsingleton.elim a b] at hd
