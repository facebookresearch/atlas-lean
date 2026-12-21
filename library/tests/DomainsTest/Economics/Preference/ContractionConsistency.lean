/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Preference.ContractionConsistency
import Mathlib.Tactic.FinCases

/-! # Tests for contraction consistency of preference-maximizing choice -/

open MathlibExt.Economics

namespace DomainsTest.Economics.Preference.ContractionConsistency

private def score (x : Fin 3) : ℕ := if x = 0 then 0 else 1

private def tiedPreference : Preference (Fin 3) where
  R x y := score y ≤ score x
  complete _ _ := le_total _ _
  trans hxy hyz := le_trans hyz hxy

-- Both top alternatives are chosen from the full menu.
example : tiedPreference.choice Set.univ = {1, 2} := by
  ext x
  simp only [Preference.choice, Set.mem_ofPred_eq, Set.mem_univ, true_and,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> simp [tiedPreference, score, Fin.forall_fin_succ]

-- The smaller menu keeps one of the tied alternatives and the strictly worse alternative.
example : tiedPreference.choice ({0, 1} : Set (Fin 3)) = {1} := by
  ext x
  simp only [Preference.choice, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  fin_cases x <;> simp [tiedPreference, score]

example : tiedPreference.choice ∅ = ∅ := by
  ext x
  simp [Preference.choice, Set.mem_ofPred_eq]

-- A client can contract without rechecking any of the preference comparisons.
example : tiedPreference.choice Set.univ ∩ {0, 1} ⊆ tiedPreference.choice {0, 1} :=
  tiedPreference.choice_inter_subset_choice (Set.subset_univ _)

end DomainsTest.Economics.Preference.ContractionConsistency
