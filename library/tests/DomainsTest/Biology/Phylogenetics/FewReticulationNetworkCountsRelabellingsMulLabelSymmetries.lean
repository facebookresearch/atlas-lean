/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.FewReticulationNetworkCountsRelabellingsMulLabelSymmetries
import Mathlib.Tactic.FinCases

/-!
# Tests for relabellings and label symmetries

The three-leaf network below has one reticulation, three distinct relabellings and two
label symmetries.
-/

namespace DomainsTest.Biology.Phylogenetics.FewReticulationNetworkRelabelling

open Domains.Biology.Phylogenetics.FewReticulationNetworkCounts
open WantedExt.Biology.Phylogenetics.FewReticulationNetworkCountsWanted
open Digraph.SecondNeighborhood (outDegree)

/-- Root `0` has children `1` and `2`, which share reticulation `3`.
Leaves `4`, `5`, and `6` descend from `1`, `2`, and `3`, respectively. -/
private def network : Digraph (Fin 7) where
  Adj u v := ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (0, 2), (1, 3), (2, 3), (1, 4), (2, 5), (3, 6)]

private instance : DecidableRel network.Adj := fun u v =>
  inferInstanceAs (Decidable (((u : ℕ), (v : ℕ)) ∈ _))

private theorem outDegree_eq (v : Fin 7) :
    outDegree network v = (Finset.univ.filter (network.Adj v)).card := by
  change Nat.card {w // network.Adj v w} = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem inDegree_eq (v : Fin 7) :
    inDegree network v = (Finset.univ.filter fun w => network.Adj w v).card := by
  rw [inDegree, Nat.card_eq_fintype_card, Fintype.card_subtype]

private theorem isNetwork : IsNetwork network 0 := by
  have topological : network.IsTopologicalOrder (finCongr (Fintype.card_fin 7).symm) := by
    intro u v
    revert u v
    decide
  refine ⟨topological.isAcyclic, ?_, ?_, ?_, ?_⟩
  · intro v
    fin_cases v
    · exact .refl
    · exact .single (by decide : network.Adj 0 1)
    · exact .single (by decide : network.Adj 0 2)
    · exact .tail (.single (by decide : network.Adj 0 1)) (by decide : network.Adj 1 3)
    · exact .tail (.single (by decide : network.Adj 0 1)) (by decide : network.Adj 1 4)
    · exact .tail (.single (by decide : network.Adj 0 2)) (by decide : network.Adj 2 5)
    · exact .tail
        (.tail (.single (by decide : network.Adj 0 1)) (by decide : network.Adj 1 3))
        (by decide : network.Adj 3 6)
  · rw [inDegree_eq]
    decide
  · rw [outDegree_eq]
    decide
  · simp only [inDegree_eq, outDegree_eq]
    decide

private def leafLabel (i : Fin 3) : Fin 7 :=
  ⟨4 + i.val, by omega⟩

private def labelledNetwork : LeafLabelled 7 3 :=
  ⟨(network, 0, leafLabel), by decide, by
    change ∀ v, outDegree network v = 0 ↔ ∃ i, leafLabel i = v
    simp only [outDegree_eq]
    decide⟩

private theorem one_lt_labelSymmetries : 1 < labelSymmetries labelledNetwork := by
  unfold labelSymmetries
  apply Finite.one_lt_card_iff_nontrivial.mpr
  let swapLabels : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let swapVertices : Equiv.Perm (Fin 7) := Equiv.swap 1 2 * Equiv.swap 4 5
  refine ⟨⟨⟨1, 1, rfl, fun _ => rfl, fun _ _ => Iff.rfl⟩,
    ⟨swapLabels, swapVertices, ?_, ?_, ?_⟩, ?_⟩⟩
  · change swapVertices 0 = 0
    decide
  · change ∀ i, swapVertices (leafLabel (swapLabels i)) = leafLabel i
    decide
  · change ∀ u v, network.Adj u v ↔ network.Adj (swapVertices u) (swapVertices v)
    decide
  · intro h
    have h0 := congrArg (fun π => (π.val : Equiv.Perm (Fin 3)) 0) h
    exact (by decide : (0 : Fin 3) ≠ swapLabels 0) h0

example : relabellings labelledNetwork = 3 ∧ labelSymmetries labelledNetwork = 2 := by
  obtain ⟨hproduct, f, hf⟩ := relabellings_mul_labelSymmetries labelledNetwork isNetwork
  change relabellings labelledNetwork * labelSymmetries labelledNetwork = 6 at hproduct
  have hsym := one_lt_labelSymmetries
  have hf_le : f ≤ 1 := by
    by_contra! h
    have hfour : 4 ∣ labelSymmetries labelledNetwork := by
      rw [hf]
      exact Nat.pow_dvd_pow 2 h
    exact (by decide : ¬4 ∣ 6) (hproduct ▸ dvd_mul_of_dvd_right hfour _)
  have hf_eq : f = 1 := by
    rcases Nat.eq_zero_or_pos f with h | h
    · simp [hf, h] at hsym
    · omega
  rw [hf_eq] at hf
  change labelSymmetries labelledNetwork = 2 at hf
  rw [hf] at hproduct
  exact ⟨by omega, hf⟩

end DomainsTest.Biology.Phylogenetics.FewReticulationNetworkRelabelling
