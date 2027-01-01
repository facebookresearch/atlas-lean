/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.PatternMatchingRejection

/-!
# Tests for down-set graphs and path alignment

* The down-set graph of the three-element chain has an edge into its leaf.
* Two one-edge graphs with matching labels have matching paths, found by one step of the
  alignment graph, and the alignment graph of the strict order on two points has at most one edge.
* The three-element chain has a chordal (edgeless) incomparability graph and antichains of at most
  one element, so it has at most $2 \cdot 3$ down-sets.
* The empty poset also has a chordal incomparability graph and antichains of at most $0$ elements,
  but it has a down-set, so the bound $2^d |P|$ needs $P$ nonempty.
-/

namespace DomainsTest.Biology.SystemsBiology.PatternMatchingRejection

open Finset Domains.Biology.SystemsBiology.PatternMatchingRejection

/-- The leaf of the down-set graph of the three-element chain has an incoming edge. -/
theorem exists_covBy_top_fin_three : ∃ s : LowerSet (Fin 3), s ⋖ ⊤ := by
  by_contra h
  have hbot := ((lowerSet_covBy_acyclic_root_leaf (P := Fin 3)).2.1 ⊤).1
    fun s hs => h ⟨s, hs⟩
  have h0 : (0 : Fin 3) ∈ (⊤ : LowerSet (Fin 3)) := LowerSet.mem_top
  rw [hbot] at h0
  exact LowerSet.notMem_bot h0

/-- The one-edge paths $0 \to 1$ of two copies of the strict order on two points, with all labels
matching, are found by one step of the alignment graph. -/
theorem exists_matching_paths_fin_two :
    ∃ (n : ℕ) (p : Fin (n + 1) → Fin 2) (p' : Fin (n + 1) → Fin 2),
      p 0 = 0 ∧ p (Fin.last n) = 1 ∧ (∀ i : Fin n, p i.castSucc < p i.succ) ∧
      p' 0 = 0 ∧ p' (Fin.last n) = 1 ∧ ∀ i : Fin n, p' i.castSucc < p' i.succ := by
  obtain ⟨n, p, p', h0, h1, h2, h3, h4, h5, -, -⟩ :=
    (exists_matching_paths_iff_reflTransGen (· < ·) (· < ·) (fun _ : Fin 2 => ())
      (fun _ _ => ()) (fun _ : Fin 2 => ()) (fun _ _ => ()) (fun _ _ : Unit => True) 0 1 0 1).2
      ⟨trivial, Relation.ReflTransGen.single ⟨by decide, by decide, trivial, trivial⟩⟩
  exact ⟨n, p, p', h0, h1, h2, h3, h4, h5⟩

/-- The alignment graph of two copies of the strict order on two points, with all labels
matching, has at most one edge. -/
theorem card_alignment_fin_two :
    (univ.filter fun e : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) => e.1.1 < e.2.1 ∧ e.1.2 < e.2.2 ∧
        True ∧ True).card ≤ 1 := by
  have h := (card_alignment_le (· < ·) (· < ·) (fun _ : Fin 2 => ()) (fun _ _ => ())
    (fun _ : Fin 2 => ()) (fun _ _ => ()) (fun _ _ : Unit => True)).2
  exact h.trans (by decide)

/-- In a chain the incomparability graph has no edges. -/
theorem not_incomparable_adj_fin (n : ℕ) (x y : Fin n) :
    ¬ (SimpleGraph.fromRel fun a b : Fin n => ¬ a ≤ b ∧ ¬ b ≤ a).Adj x y := by
  simp only [SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩ <;> rcases le_total x y with hxy | hxy
  · exact h.1 hxy
  · exact h.2 hxy
  · exact h.2 hxy
  · exact h.1 hxy

/-- The three-element chain has at most $2 \cdot 3$ down-sets. -/
theorem card_lowerSet_fin_three_le : Nat.card (LowerSet (Fin 3)) ≤ 2 ^ 1 * 3 := by
  have hch : (SimpleGraph.fromRel fun a b : Fin 3 => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal := by
    rw [SimpleGraph.isChordal_iff_exists_perfectEliminationOrder]
    refine ⟨3, Equiv.refl _, ?_⟩
    rw [SimpleGraph.isPerfectEliminationOrder_iff]
    intro i j k _ _ _ hj _
    exact absurd hj (not_incomparable_adj_fin 3 _ _)
  have hd : ∀ A : Finset (Fin 3), IsAntichain (· ≤ ·) (A : Set (Fin 3)) → A.card ≤ 1 := by
    intro A hA
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    by_contra hne
    rcases le_total a b with h | h
    · exact hA ha hb hne h
    · exact hA hb ha (Ne.symm hne) h
  have := card_lowerSet_le_of_isChordal hch 1 hd
  simpa using this

/-- The empty poset meets the other hypotheses with $d = 0$ but has one down-set, more than
$2^0 \cdot 0$: the bound needs $P$ nonempty. -/
theorem empty_poset_exceeds_bound :
    (SimpleGraph.fromRel fun a b : Empty => ¬ a ≤ b ∧ ¬ b ≤ a).IsChordal ∧
      (∀ A : Finset Empty, IsAntichain (· ≤ ·) (A : Set Empty) → A.card ≤ 0) ∧
      2 ^ 0 * Fintype.card Empty < Nat.card (LowerSet Empty) := by
  refine ⟨?_, fun A _ => by simp [Finset.eq_empty_of_isEmpty A], ?_⟩
  · rw [SimpleGraph.isChordal_iff_exists_perfectEliminationOrder]
    refine ⟨0, Equiv.equivOfIsEmpty _ _, ?_⟩
    rw [SimpleGraph.isPerfectEliminationOrder_iff]
    intro i
    exact i.elim0
  · have : Finite (LowerSet Empty) :=
      Finite.of_injective (fun s : LowerSet Empty => (s : Set Empty)) SetLike.coe_injective
    have : Nonempty (LowerSet Empty) := ⟨⊥⟩
    simp

end DomainsTest.Biology.SystemsBiology.PatternMatchingRejection
