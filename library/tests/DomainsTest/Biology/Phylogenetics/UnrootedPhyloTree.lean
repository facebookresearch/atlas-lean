/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.NoCommonMechanismParsimonyIsGreatestCharProbUnrooted

open WantedExt.Biology.ComputationalBiology.NoCommonMechanismParsimonyWanted

-- The underlying graph of an unrooted phylogenetic tree is a tree.
example {X : Type} (T : UnrootedPhyloTree X) : T.G.IsTree :=
  T.isTree

-- Every labelled vertex is a leaf.
example {X : Type} (T : UnrootedPhyloTree X) (x : X) : T.G.degree (T.label x) = 1 :=
  (T.degree_eq_one_iff _).2 ⟨x, rfl⟩

/-- The star `K_{1,3}` on `Fin 4`, with centre `0`. -/
private def star : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ (u = 0 ∨ v = 0)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel star.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ (u = 0 ∨ v = 0)))

/-- The three taxa `Fin 3` sit on the leaves `1`, `2`, `3`. -/
private def starLabels (x : Fin 3) : Fin 4 := ⟨x.val + 1, by omega⟩

private theorem star_isTree : star.IsTree := by
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨SimpleGraph.Connected.of_isUniversal (v := 0) ?_, ?_⟩
  · intro v hv
    exact ⟨hv, Or.inl rfl⟩
  · rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    decide

-- Non-vacuity: the star `K_{1,3}` with three labelled leaves is an unrooted phylogenetic tree.
example : UnrootedPhyloTree (Fin 3) where
  V := Fin 4
  G := star
  isTree := star_isTree
  label := starLabels
  label_injective := by
    intro x y h
    apply Fin.ext
    have he := congrArg Fin.val h
    dsimp [starLabels] at he
    omega
  degree_eq_one_iff := by
    intro v
    fin_cases v
    · simp only [Set.mem_range]
      constructor
      · intro h
        exact absurd h (by decide)
      · rintro ⟨x, hx⟩
        exact absurd (congrArg Fin.val hx) (by simp [starLabels])
    · exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
    · exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
  three_le_degree := by
    intro v hv
    fin_cases v
    · decide
    · exact (hv ⟨0, rfl⟩).elim
    · exact (hv ⟨1, rfl⟩).elim
    · exact (hv ⟨2, rfl⟩).elim
