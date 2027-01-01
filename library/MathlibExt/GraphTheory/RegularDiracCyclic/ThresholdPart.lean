/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RegularDiracCyclic.CutMoves

/-!
# Trimming an oversized cut part

A minimum of the internal edge count with a size penalty controls the degrees of both the
removed and the retained vertices.
-/

namespace SimpleGraph
open Finset

/-- From a part `Q` with at least `n` vertices, remove vertices to obtain `A` with `|A| ≥ n`.
Every removed vertex has at least `g` neighbours left in `A`. Unless `|A| = n`, every vertex
left in `A` has at most `g` neighbours there. -/
public theorem exists_threshold_part {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {n : ℕ} (Q : Finset V) (hQ : n ≤ Q.card) (g : ℕ) :
    ∃ A ⊆ Q, n ≤ A.card ∧ (∀ v ∈ Q \ A, g ≤ (G.neighborFinset v ∩ A).card) ∧
      (n < A.card → ∀ v ∈ A, (G.neighborFinset v ∩ A).card ≤ g) := by
  let F := Q.powerset.filter fun S ↦ n ≤ S.card
  let cost (S : Finset V) := (G.interedges S S).card + 2 * g * (Q.card - S.card)
  have memF (X : Finset V) : X ∈ F ↔ X ⊆ Q ∧ n ≤ X.card := by simp [F]
  obtain ⟨A, hA, best⟩ := exists_min_image F cost ⟨Q, (memF Q).mpr ⟨Subset.rfl, hQ⟩⟩
  obtain ⟨hAQ, ha⟩ := (memF A).mp hA
  refine ⟨A, hAQ, ha, ?_, ?_⟩
  · intro v hv
    obtain ⟨hvQ, hvA⟩ := mem_sdiff.mp hv
    have hplus : insert v A ⊆ Q := insert_subset hvQ hAQ
    have hsize := card_le_card hplus
    have he := card_insert_of_notMem hvA
    have hb := best (insert v A) ((memF _).mpr ⟨hplus, by omega⟩)
    dsimp only [cost] at hb
    rw [G.card_internal_insert hvA, he] at hb
    have hd : Q.card - A.card = (Q.card - (A.card + 1)) + 1 := by omega
    rw [hd, Nat.mul_add, Nat.mul_one] at hb
    omega
  · intro hlarge v hv
    have hsub := (erase_subset v A).trans hAQ
    have hsize := card_le_card hAQ
    have he := card_erase_add_one hv
    have hb := best (A.erase v) ((memF _).mpr ⟨hsub, by omega⟩)
    dsimp only [cost] at hb
    have he' := G.card_internal_insert (notMem_erase v A)
    have hrow : G.neighborFinset v ∩ A.erase v = G.neighborFinset v ∩ A := by
      ext z
      by_cases hz : z = v <;> simp [hz]
    rw [insert_erase hv, hrow] at he'
    have hd : Q.card - (A.erase v).card = Q.card - A.card + 1 := by omega
    rw [hd, Nat.mul_add, Nat.mul_one] at hb
    omega

end SimpleGraph
