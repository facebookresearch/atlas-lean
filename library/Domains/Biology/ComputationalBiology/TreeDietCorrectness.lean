/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.TreeDietColorings
public import Domains.Biology.ComputationalBiology.TreeDietRecurrence

/-!
# Correctness of the tree-diet dynamic program

Let `T` be a rooted tree of bags whose bags containing each vertex are connected and whose root
bag is empty. Marchand, Ponty and Bulteau's dynamic program `dp` evaluates the recurrence of their
Theorem 6 from the leaves to the root. At the root and the coloring of the empty root bag, it
returns the number of edges of a graph `G` minus the number of edges lost by a solution of
Tree-Diet (their Theorem 7).

## Main results

* `dp_root_eq_card_sub_card_lostEdges`: Theorem 7. If `T` has connected occurrences, an empty root
  bag and width `tw`, `tw' < tw` and `b` is a solution of Tree-Diet for `G` with `d = tw - tw'`,
  then `dp G tw' 0 (fun _ => red)` is the number of edges of `G` minus the number of edges lost
  by `b`.

## Implementation notes

The proof follows the source's. With connected occurrences, the recurrence for the cells
(`cell_eq_recurrence`, Theorem 6) and induction from the leaves, as children are numbered after
their parents, show that `dp` computes the table: `dp i f = cell i f` for every node `i` and
coloring `f` of the bag of `i` (`dp_eq_cell`). When the root bag is empty, the cell of the root
at the coloring of its bag is the largest number of realizable edges of a valid coloring with at
most `tw' + 1` green vertices in every bag (`⊥` if there is none); when moreover `T` has
connected occurrences and width `tw ≥ tw'`, these colorings are the `(tw - tw')`-diet-valid
colorings. By Proposition 1 (`exists_isDTreeDiet_iff_exists_isDietValid`), with connected
occurrences, they lose the same sets of edges as the `(tw - tw')`-tree-diets, and the realizable
and the lost edges of a coloring partition the edges (`card_visibleEdges_add_card_lostEdges`).

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, section "FPT algorithm": Theorem 7 and its proof.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.TreeDiet

open Finset

namespace RootedBagTree

variable {V : Type*}

section Table

variable [DecidableEq V] [Fintype V] {T : RootedBagTree V}

-- Every coloring in `compatible i j f m` is a coloring of the bag of `j`, red outside it.
theorem compatible_subset_bagColorings (i j : Fin (T.n + 1)) (f : V → Color)
    (m : V → Fin (T.n + 1)) : T.compatible i j f m ⊆ bagColorings (T.bag j) := by
  intro f' hf'
  rw [compatible, Fintype.mem_piFinset] at hf'
  rw [bagColorings, Fintype.mem_piFinset]
  intro u
  by_cases hu : u ∈ T.bag j
  · simp [hu]
  · have := hf' u
    simp only [allowedColors, hu, ↓reduceIte, mem_singleton] at this
    simp [hu, this]

-- With connected occurrences, the dynamic program computes the table: `dp i f = cell i f` for
-- every node `i` and coloring `f` of the bag of `i`.
theorem dp_eq_cell (hT : T.IsConnectedOccurrences) (G : SimpleGraph V) [DecidableRel G.Adj]
    (tw' : ℕ) (i : Fin (T.n + 1)) {f : V → Color} (hf : f ∈ bagColorings (T.bag i)) :
    T.dp G tw' i f = T.cell G tw' i f := by
  induction i using WellFoundedGT.induction generalizing f with
  | _ i ih =>
  rw [dp_eq]
  split_ifs with hg
  · rw [T.cell_eq_recurrence hT G tw' i f hf hg]
    unfold recurrence
    refine Finset.sup_congr rfl fun m _ => Finset.sum_congr rfl fun j hj =>
      Finset.sup_congr rfl fun f' hf' => ?_
    rw [ih j (T.lt_of_mem_children hj) (compatible_subset_bagColorings i j f m hf')]
  · -- With more than `tw' + 1` green vertices at `i`, no coloring is admissible.
    have : T.cellColorings tw' i f = ∅ := by
      refine eq_empty_of_forall_notMem fun col hcol => hg ?_
      obtain ⟨hfi, -, hgb⟩ := T.mem_cellColorings.1 hcol
      rw [greens_eq_greenBag hf hfi]
      exact hgb i (T.mem_subtree_self i)
    rw [cell, this, Finset.sup_empty]

end Table

section Root

variable {T : RootedBagTree V}

-- Every node lies in the subtree of the root.
theorem mem_subtree_zero (j : Fin (T.n + 1)) : j ∈ T.subtree 0 :=
  T.mem_subtree_iff.2 ⟨j.val, T.parent_iterate_eq_zero le_rfl⟩

-- When the root bag is empty, a coloring is valid below the root exactly when it is valid.
theorem isValidBelow_zero_iff [DecidableEq V] (h0 : T.bag 0 = ∅)
    {col : Fin (T.n + 1) → V → Color} : T.IsValidBelow col 0 ↔ T.IsValidColoring col := by
  refine ⟨fun h j => ?_, fun h => h.isValidBelow 0⟩
  obtain ⟨h123, h4⟩ := h j (mem_subtree_zero j)
  rcases eq_or_ne j 0 with rfl | hj
  · exact ⟨fun v hv => by simp [h0] at hv, fun h => absurd rfl h, fun h => absurd rfl h, h4⟩
  · exact ⟨(h123 hj).1, (h123 hj).2.1, (h123 hj).2.2, h4⟩

-- When the root bag is empty, the edges green together strictly below the root but not at the
-- root are the realizable edges.
theorem belowEdges_zero [DecidableEq V] [Fintype V] (h0 : T.bag 0 = ∅) (G : SimpleGraph V)
    [DecidableRel G.Adj] (col : Fin (T.n + 1) → V → Color) :
    T.belowEdges G col 0 = T.realizableEdges G col := by
  have hg0 : T.greenBag col 0 = ∅ := by simp [greenBag, h0]
  unfold belowEdges realizableEdges visibleEdges
  refine filter_congr fun e _ => ?_
  rw [hg0]
  constructor
  · rintro ⟨⟨j, -, -, hj⟩, -⟩
    exact ⟨j, hj⟩
  · rintro ⟨j, hj⟩
    change e ∈ (T.greenBag col j).sym2 at hj
    refine ⟨⟨j, mem_subtree_zero j, ?_, hj⟩, by simp⟩
    rintro rfl
    simp [hg0] at hj

end Root

/-! ### Theorem 7 -/

/-- **The dynamic program solves Tree-Diet.** Let `T` be a rooted tree of bags whose bags
containing each vertex are connected and whose root bag is empty, let `G` be a graph on the
vertex type, let `T` have width `tw` and let `tw' < tw` be a target width. If `b` is a solution
of Tree-Diet for `G` with `d = tw - tw'`, then the dynamic program `dp` with target `tw'`,
evaluated at the root and the coloring of the empty root bag, equals the number of edges of `G`
minus the number of edges lost by `b`.

Source claims: In the proof of Theorem 7, Marchand, Ponty and Bulteau take a tree
decomposition $T$ of $G$ with an empty root bag $R$. The entry $c(R, \varnothing)$
gives the maximum number of edges that can remain realizable under a $d$-diet.

Source: B. Marchand, Y. Ponty and L. Bulteau, "Tree diet: reducing the treewidth to unlock FPT
algorithms in RNA bioinformatics", Algorithms for Molecular Biology 17 (2022), article 8,
doi:10.1186/s13015-022-00213-z, Theorem 7 and its proof. -/
theorem dp_root_eq_card_sub_card_lostEdges [DecidableEq V] [Fintype V] (T : RootedBagTree V)
    (hT : T.IsConnectedOccurrences) (h0 : T.bag 0 = ∅) (G : SimpleGraph V) [DecidableRel G.Adj]
    {tw tw' : ℕ} (hw : T.width = tw) (htw : tw' < tw) {b : Fin (T.n + 1) → Finset V}
    (hb : T.IsTreeDietSolution G (tw - tw') b) :
    T.dp G tw' 0 (fun _ => .red) =
      ((G.edgeFinset.card - ((T.withBags b).lostEdges G).card : ℕ) : WithBot ℕ) := by
  have hred : (fun _ => Color.red) ∈ bagColorings (T.bag 0) := by
    rw [bagColorings, Fintype.mem_piFinset]
    intro v
    split_ifs <;> simp
  -- The colorings admissible at the root are the `(tw - tw')`-diet-valid colorings.
  have hadm : ∀ col, col ∈ T.cellColorings tw' 0 (fun _ => .red) ↔
      T.IsDietValid (tw - tw') col := by
    intro col
    rw [mem_cellColorings, isValidBelow_zero_iff h0]
    constructor
    · rintro ⟨-, hcol, hgb⟩
      exact ⟨hcol, ((T.isDTreeDiet_iff hw htw.le _).2
        ⟨hcol.isTreeDiet_greenBag hT, fun j => hgb j (mem_subtree_zero j)⟩).2⟩
    · rintro ⟨hcol, hwd⟩
      exact ⟨fun v hv => by simp [h0] at hv, hcol, fun j _ =>
        ((T.isDTreeDiet_iff hw htw.le _).1 ⟨hcol.isTreeDiet_greenBag hT, hwd⟩).2 j⟩
  -- The edges counted at the root are the edges not lost by the green tree.
  have hcard : ∀ col, (T.belowEdges G col 0).card =
      G.edgeFinset.card - ((T.greenTree col).lostEdges G).card := by
    intro col
    have := (T.greenTree col).card_visibleEdges_add_card_lostEdges G
    rw [belowEdges_zero h0, realizableEdges]
    omega
  rw [T.dp_eq_cell hT G tw' 0 hred, cell]
  apply le_antisymm
  · refine Finset.sup_le fun col hcol => ?_
    obtain ⟨b', hb', hL⟩ := (T.exists_isDTreeDiet_iff_exists_isDietValid hT G (tw - tw') _).2
      ⟨col, (hadm col).1 hcol, rfl⟩
    have hle := hb.2 b' hb'
    rw [hL] at hle
    rw [hcard col]
    exact_mod_cast Nat.sub_le_sub_left hle _
  · obtain ⟨col, hcol, hL⟩ := (T.exists_isDTreeDiet_iff_exists_isDietValid hT G (tw - tw') _).1
      ⟨b, hb.1, rfl⟩
    refine le_of_eq_of_le ?_ (Finset.le_sup (f := fun c => ((T.belowEdges G c 0).card : WithBot ℕ))
      ((hadm col).2 hcol))
    rw [hcard col, hL]

end RootedBagTree

end Domains.Biology.ComputationalBiology.TreeDiet
