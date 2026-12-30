/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TBRNeighbourhood
import CSLibExt.Bioinformatics.Phylogenetics.QuartetSupport

/-! # Quartet tests for TBR operations and neighbours -/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open Cslib.Bioinformatics.Phylogenetics.Splits
open WantedExt.Biology.ComputationalBiology.TBRAgreementForestWanted
open Biology.Phylogenetics.TBR

namespace TBRNeighbourhoodTest

private def first : Finset (Finset (Fin 4)) := {{1}, {2}, {3}, {1, 2}, {1, 2, 3}}
private def second : Finset (Finset (Fin 4)) := {{1}, {2}, {3}, {1, 3}, {1, 2, 3}}

private theorem first_hierarchy : IsBinaryHierarchy (Finset.univ.erase 0) first := by
  unfold IsBinaryHierarchy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

private theorem second_hierarchy : IsBinaryHierarchy (Finset.univ.erase 0) second := by
  unfold IsBinaryHierarchy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

-- The unique internal split contributes 2 · 2 once. Joining the cherry {1, 2}
-- leaves three branches, so this quartet is complete.
example : ∃ T : UnrootedBinaryTree (Fin 4), splitProductSum T 0 = 4 ∧ IsComplete T := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq 0 first first_hierarchy
  refine ⟨T, ?_, ?_⟩
  · rw [splitProductSum_of_clusterSet_eq hT]
    decide
  · apply isComplete_of_quartet_split (x := 1) (y := 2) (by decide)
    apply mem_edgeSplits_of_mem_clusterSet (a := 0)
    rw [hT]
    decide

private theorem small (T U : UnrootedBinaryTree (Fin 4)) {L : Finset (Fin 4)}
    (h : L.card < 4) : RestrictionsAgree T U L := by
  intro a ha b hb c hc d hd hn
  have hs : [a, b, c, d].toFinset ⊆ L := by
    simp [Finset.insert_subset_iff, ha, hb, hc, hd]
  have hh := Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hh
  exact (h.not_ge hh).elim

-- Two distinct pendant cuts yield the same new labelled quartet. The opposite
-- orientation of a cut must not add a third operation.
example : ∃ T U : UnrootedBinaryTree (Fin 4),
    let cut := fun A : Finset (Fin 4) => (s(A, Aᶜ), Quot.mk UnrootedBinaryTree.Iso U)
    cut {1} ≠ cut {2} ∧ cut {1} = cut {1}ᶜ ∧
    cut {1} ∈ operations (IsSPRAt T) ∧ cut {2} ∈ operations (IsSPRAt T) ∧
    Quot.mk _ U ∈ neighbourhood (IsTBRAt T) := by
  obtain ⟨T, hT⟩ := exists_clusterSet_eq 0 first first_hierarchy
  obtain ⟨U, hU⟩ := exists_clusterSet_eq 0 second second_hierarchy
  have hne : ¬ T.Iso U := by
    intro h
    have he := clusterSet_eq_of_iso h 0
    rw [hT, hU] at he
    exact (by decide : first ≠ second) he
  have move (x : Fin 4) (hx : {x} ∈ first) (hx' : {x} ∈ second) : IsSPRAt T U {x} := by
    refine IsSPRAt.of_singleton ?_ ?_ hne (small T U (by simp [Finset.card_compl]))
    · exact mem_edgeSplits_of_mem_clusterSet (a := 0) (hT.symm ▸ hx)
    · exact mem_edgeSplits_of_mem_clusterSet (a := 0) (hU.symm ▸ hx')
  have h₁ := move 1 (by decide) (by decide)
  have h₂ := move 2 (by decide) (by decide)
  refine ⟨T, U, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have he := congrArg Prod.fst h
    exact (by decide : s(({1} : Finset (Fin 4)), {1}ᶜ) ≠ s({2}, {2}ᶜ)) he
  · exact Prod.ext (by simp only [compl_compl, Sym2.eq_swap (a := ({1} : Finset (Fin 4)))]) rfl
  · exact mem_operations h₁
  · exact mem_operations h₂
  · have hs := exists_isTBRAt_iff.mp ⟨{1}, h₁.isTBRAt⟩
    exact mem_tbr_neighbourhood_iff.mpr ⟨U, hs.1, hs.2, rfl⟩

-- A self-reconnection never counts, even if the restrictions agree on both sides.
example {n : ℕ} (T : UnrootedBinaryTree (Fin n)) (A : Finset (Fin n)) : ¬ IsTBRAt T T A :=
  fun h => (exists_isTBRAt_iff.mp ⟨A, h⟩).2 ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩

end TBRNeighbourhoodTest
