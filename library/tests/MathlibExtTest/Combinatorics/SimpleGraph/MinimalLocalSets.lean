/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all MathlibExt.Combinatorics.SimpleGraph.MinimalLocalSets
import Mathlib.Combinatorics.SimpleGraph.Hasse

open SimpleGraph SimpleGraph.LocalSets Finset

private instance {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) : Decidable (IsMinimalLocalSet G S) := by
  unfold IsMinimalLocalSet; infer_instance

-- On C4, the only inclusion-minimal supports are the two opposite pairs. In particular,
-- the closed neighborhood of 0 contains a minimal support but not one passing through 0.
private abbrev square := cycleGraph 4
private lemma square_sets : ∀ S : Finset (Fin 4), IsMinimalLocalSet square S ↔
    S = {0, 2} ∨ S = {1, 3} := by decide +kernel

example : localSupport square {0} = {0, 1, 3} ∧
    ¬∃ L ⊆ localSupport square {0}, IsMinimalLocalSet square L ∧ 0 ∈ L := by
  decide +kernel

-- A small explicit rank oracle. Opposite pairs have cut-rank one, adjacent pairs
-- have cut-rank two. Certify the entire table using generator counts, independently
-- of the cut-rank search procedure being tested.
private def squareRank (A : Finset (Fin 4)) : ℕ :=
  if A.card = 0 ∨ A.card = 4 then 0 else if A.card = 2 ∧ A ≠ {0, 2} ∧ A ≠ {1, 3} then 2 else 1

private lemma square_rank_correct (A : Finset (Fin 4)) :
    squareRank A = square.cutRank (A : Set (Fin 4)) := by
  have tab : ∀ S : Finset (Fin 4), (univ.filter (fun D => localSupport square D ⊆ S)).card =
      2 ^ (S.card - squareRank S) ∧ squareRank S ≤ S.card := by decide +kernel
  have o := card_generators_within square A
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at o
  have h := Nat.pow_right_injective (by decide : 2 ≤ 2) ((tab A).1.symm.trans o)
  have b : square.cutRank (A : Set (Fin 4)) ≤ A.card := by
    obtain ⟨B, sub, _, _, eq, _⟩ := full_sets_on_both_sides square A _ le_rfl
    exact eq ▸ card_le_card sub
  have le := (tab A).2; omega

example : through squareRank (0 : Fin 4) = {0, 2} := by
  obtain ⟨min, mem⟩ := through_spec square squareRank square_rank_correct 0
  rcases (square_sets _).mp min with eq | eq
  · exact eq
  · rw [eq] at mem; simp at mem

-- Run the search itself. A triangle has two different minimal sets through vertex 0.
-- The order used to prune its opposite side selects vertex 2, not vertex 1.
private def triangleRank (A : Finset (Fin 3)) : ℕ :=
  if A = ∅ ∨ A = univ then 0 else 1

example : IsMinimalLocalSet (⊤ : SimpleGraph (Fin 3)) {0, 1} ∧
    IsMinimalLocalSet (⊤ : SimpleGraph (Fin 3)) {0, 2} ∧
    through triangleRank (0 : Fin 3) = {0, 2} := by decide +kernel

-- The single edge has three different generators for the same two-vertex support.
example : let G := (⊤ : SimpleGraph (Fin 2))
    IsMinimalLocalSet G univ ∧ generators G univ = {{0},{1},{0, 1}} := by decide +kernel

-- Minimal does not mean smallest: P5 has a minimal triple and a minimal pair.
example : let G := pathGraph 5
    IsMinimalLocalSet G {0, 1} ∧ IsMinimalLocalSet G {0, 2, 4} ∧
    generators G {0, 2, 4} = {{0, 2, 4}} := by
  decide +kernel

-- Every triple of the five-cycle is minimal. Thus this example actually needs
-- the +1 in the upper bound at order five.
example : ∀ S : Finset (Fin 5), IsMinimalLocalSet (cycleGraph 5) S ↔ S.card = 3 := by decide +kernel

-- The empty graph admits an empty cover without ever postulating a vertex.
example : ∃ C : Finset (Finset (Fin 0)), C = ∅ ∧ C.biUnion id = univ := by
  obtain ⟨C, sz, _, cover⟩ := exists_minimal_cover (⊥ : SimpleGraph (Fin 0))
  exact ⟨C, card_eq_zero.mp (by simpa using sz), cover⟩
