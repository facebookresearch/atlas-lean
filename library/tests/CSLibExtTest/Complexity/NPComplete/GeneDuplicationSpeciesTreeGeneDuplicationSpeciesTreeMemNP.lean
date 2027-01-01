/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GeneDuplicationSpeciesTreeGeneDuplicationSpeciesTreeMemNP

namespace CSLibExtTest.Complexity.NPComplete
namespace GeneDuplicationSpeciesTreeGeneDuplicationSpeciesTreeMemNP

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.NPComplete.GeneDuplicationSpeciesTree
open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount (IsBinaryHierarchy)

private abbrev gene : GeneTree :=
  ([0, 0, 1], [[0], [1], [2], [0, 1], [0, 1, 2]])

private abbrev sample (budget : ℕ) : GeneDuplicationSpeciesTreeInstance :=
  (2, [gene, gene], budget)

private abbrev twoSpecies : Finset (Finset ℕ) := {{0, 1}, {0}, {1}}

/-- The cluster joining the two leaves labeled zero is duplicated in every reconciliation. -/
private theorem forced (S : Finset (Finset ℕ)) : IsDuplication S gene {0, 1} := by
  refine ⟨{1}, by decide, by decide, by decide, fun E _ h => ?_⟩
  have labels : species gene {0, 1} = species gene {1} := by decide
  exact labels ▸ h

private theorem cost_pos (S : Finset (Finset ℕ)) : 1 ≤ duplications S gene := by
  classical
  unfold duplications
  apply Finset.one_le_card.mpr
  exact ⟨{0, 1}, Finset.mem_filter.mpr ⟨by decide, forced S⟩⟩

private theorem feasible_two : GeneDuplicationSpeciesTreeFeasible (sample 2) := by
  have onlyPair : ∀ C ∈ geneClusters gene, IsDuplication twoSpecies gene C → C = {0, 1} := by
    unfold IsDuplication
    decide
  have cost : duplications twoSpecies gene ≤ 1 := by
    classical
    unfold duplications
    refine (Finset.card_le_card (t := {({0, 1} : Finset ℕ)}) ?_).trans_eq (Finset.card_singleton _)
    intro C hC
    obtain ⟨hm, hd⟩ := Finset.mem_filter.mp hC
    exact Finset.mem_singleton.mpr (onlyPair C hm hd)
  refine ⟨twoSpecies, by unfold IsBinaryHierarchy; decide, ?_⟩
  simpa [sample] using Nat.add_le_add cost cost

private theorem sample_wellFormed : WellFormed (sample 2) := by
  refine ⟨by decide, by decide, fun G hG => ?_⟩
  have he : G = gene := by simpa [sample] using hG
  subst G
  exact ⟨by decide, by decide, by unfold IsBinaryHierarchy; decide⟩

/-- Both copies of the gene tree incur a duplication. The same verifier accepts at
budget two with a bounded witness and rejects every bounded witness at budget one. -/
example :
    ∃ p : Polynomial ℕ, ∃ verify : (List Bool × List Bool) → Bool,
      MetaMathlibExt.ComplexityTheory.IsPolyTime verify ∧
      (∃ w, w.length ≤ p.eval (bitEncode (sample 2)).length ∧
        verify (bitEncode (sample 2), w) = true) ∧
      (∀ w, w.length ≤ p.eval (bitEncode (sample 1)).length →
        verify (bitEncode (sample 1), w) = false) := by
  obtain ⟨p, verify, hp, hv⟩ := geneDuplicationSpeciesTree_mem_NP
  refine ⟨p, verify, hp, (hv _).mp ?_, ?_⟩
  · simp [geneDuplicationSpeciesTreeDec, sample_wellFormed, feasible_two]
  · intro w hw
    rw [← Bool.not_eq_true]
    intro h
    have ha := (hv _).mpr ⟨w, hw, h⟩
    simp only [geneDuplicationSpeciesTreeDec, bitDecode_bitEncode, decide_eq_true_eq] at ha
    obtain ⟨_, S, _, hcost⟩ := ha
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hcost
    have := cost_pos S
    omega

end GeneDuplicationSpeciesTreeGeneDuplicationSpeciesTreeMemNP
end CSLibExtTest.Complexity.NPComplete
