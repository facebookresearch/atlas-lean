/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes

namespace DomainsTest.Biology.Phylogenetics.MarkovBranchingTreeShapes

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes

-- `t_n = (2n - 3)!!` for small `n`, with `t_1 = t_2 = 1`.
example : treeCount 1 = 1 ∧ treeCount 2 = 1 ∧ treeCount 3 = 3 ∧ treeCount 4 = 15 := by
  simp only [treeCount_def]
  decide

-- Three trees carry the tips `1, 2, 3`, and fifteen carry `1, 2, 3, 4`.
example : Nat.card (RootedBinaryTree (Finset.Icc 1 3)) = 3 := by
  rw [nat_card_rootedBinaryTree_Icc (n := 3) (by norm_num), treeCount_def]
  decide

example : Nat.card (RootedBinaryTree (Finset.Icc 1 4)) = 15 := by
  rw [nat_card_rootedBinaryTree_Icc (n := 4) (by norm_num), treeCount_def]
  decide

-- Under the uniform model on four tips a root subtree chosen uniformly at random has one, two or
-- three tips with probabilities `2/5`, `1/5` and `2/5`; the balanced split `2 + 2` is the rarest.
example : pdaSplit 4 1 = 2 / 5 ∧ pdaSplit 4 2 = 1 / 5 ∧ pdaSplit 4 3 = 2 / 5 := by
  have h1 : treeCount 1 = 1 := by rw [treeCount_def]; decide
  have h2 : treeCount 2 = 1 := by rw [treeCount_def]; decide
  have h3 : treeCount 3 = 3 := by rw [treeCount_def]; decide
  have h4 : treeCount 4 = 15 := by rw [treeCount_def]; decide
  simp only [pdaSplit_def, h1, h2, h3, h4, show Nat.choose 4 1 = 4 by decide,
    show Nat.choose 4 2 = 6 by decide, show Nat.choose 4 3 = 4 by decide]
  norm_num

-- The uniform law gives each of the three trees on `1, 2, 3` probability `1/3`.
example (τ : RootedBinaryTree (Finset.Icc 1 3)) : pdaLaw _ τ = 1 / 3 := by
  have h3 : treeCount 3 = 3 := by rw [treeCount_def]; decide
  simp [pdaLaw_def, h3]

-- The splitting laws of the uniform model on six tips sum to one: the numerators
-- `C(6, i) t_i t_{6-i}` add up to `2 t_6`.
example : ∑ i ∈ Finset.Icc 1 5, Nat.choose 6 i * treeCount i * treeCount (6 - i) =
    2 * treeCount 6 :=
  sum_pdaSplit_numerator (by norm_num)

-- Deleting the tip `3` from the tree `((1, 2), 3)` leaves the cherry `(1, 2)`.
example : deleteTip 3 (erase_Icc_succ 2)
    (⟦⟨.node (.node (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩⟧ :
      RootedBinaryTree (Finset.Icc 1 3)) = some ⟦⟨.node (.leaf 1) (.leaf 2), by decide⟩⟧ := by
  have h12 : eraseLeaf 3 (.node (.leaf 1) (.leaf 2)) = some (.node (.leaf 1) (.leaf 2)) :=
    eraseLeaf_node_of_some (by simp) (by simp)
  exact (deleteTip_mk _ _ _).trans
    (deleteDrawing_of_eraseLeaf_some _ (eraseLeaf_node_of_right_none h12 (by simp)) _)

-- Deleting the tip `2` from `((1, 2), 3)` suppresses the parent of `2`: the cherry `(1, 3)`.
example : deleteTip 2 (X := Finset.Icc 1 3) (Y := {1, 3}) (by decide)
    (⟦⟨.node (.node (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩⟧ :
      RootedBinaryTree (Finset.Icc 1 3)) = some ⟦⟨.node (.leaf 1) (.leaf 3), by decide⟩⟧ := by
  have h12 : eraseLeaf 2 (.node (.leaf 1) (.leaf 2)) = some (.leaf 1) :=
    eraseLeaf_node_of_right_none (by simp) (by simp)
  exact (deleteTip_mk _ _ _).trans
    (deleteDrawing_of_eraseLeaf_some _ (eraseLeaf_node_of_some h12 (by simp)) _)

/-- The ranked history of three lineages that first merges lineages `1` and `2`, then the
two lineages left. -/
def mergeLastPairFirst : RankedHistory 3
  | ⟨0, _⟩ => ⟨{⟨1, by simp⟩, ⟨2, by simp⟩}, Finset.card_pair (by simp)⟩
  | ⟨1, _⟩ => ⟨{⟨0, by simp⟩, ⟨1, by simp⟩}, Finset.card_pair (by simp)⟩
  | ⟨k + 2, hk⟩ => absurd hk (by omega)

-- On the tips `1, 2, 3` that history first joins the tips `2` and `3`, then joins their
-- ancestor with `1`: the tree `(1, (2, 3))`.
example : rankedHistoryTree (Finset.Icc 1 3) mergeLastPairFirst =
    .node (.leaf 1) (.node (.leaf 2) (.leaf 3)) := by
  have hs : (Finset.Icc 1 3).sort (· ≤ ·) = [1, 2, 3] :=
    List.Perm.eq_of_pairwise' (Finset.pairwise_sort _ _) (by decide)
      (Multiset.coe_eq_coe.mp (by rw [Finset.sort_eq]; decide))
  have hstep : historyStep (Finset.Icc 1 3) mergeLastPairFirst = fun ds i =>
      let s : Finset ℕ := (mergeLastPairFirst i).1.map Fin.valEmbedding
      (ds.set (s.min.getD 0) (.node (ds.getD (s.min.getD 0) (.leaf 0))
        (ds.getD (s.max.getD 0) (.leaf 0)))).eraseIdx (s.max.getD 0) := by
    funext ds i
    exact (historyStep_def _ _ _ _).trans (mergeDrawings_def _ _ _)
  refine (rankedHistoryTree_def _ _).trans ?_
  rw [hstep, hs]
  decide

-- The internal vertices of `((1, 2), 3)` have three and two tips below them, so the product of
-- the identity over them is `3 * 2 = 6`.
example : vertexProd (fun m => (m : ℝ))
    (⟦⟨.node (.node (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩⟧ :
      RootedBinaryTree (Finset.Icc 1 3)) = 6 := by
  refine (vertexProd_mk _ _).trans ?_
  simp [PlaneTree.leaves]
  norm_num

-- Deleting the only tip leaves nothing, and deleting the absent label `4` from the cherry
-- `(1, 2)` changes nothing.
example : eraseLeaf 1 (.leaf 1) = none := by simp

example : eraseLeaf 4 (.node (.leaf 1) (.leaf 2)) = some (.node (.leaf 1) (.leaf 2)) :=
  eraseLeaf_node_of_some (by simp) (by simp)

example : deleteTip 1 (X := {1}) (Y := ∅) (by decide)
    (⟦⟨.leaf 1, by decide⟩⟧ : RootedBinaryTree {1}) = none := by
  exact (deleteTip_mk _ _ _).trans (deleteDrawing_of_eraseLeaf_none _ (by simp))

-- At `β = 0` the beta-splitting law on five tips is uniform on `{1, 2, 3, 4}`.
example : ∀ i ∈ Finset.Icc 1 4, betaSplit 0 5 i = 1 / 4 := fun i hi => by
  rw [betaSplit_zero (by norm_num) hi, ermSplit_def]
  norm_num

-- The unlabelled shape of `((1, 2), 3)` is a cherry joined with a leaf.
example : unlabelledShape
    (⟦⟨.node (.node (.leaf 1) (.leaf 2)) (.leaf 3), by decide⟩⟧ :
      RootedBinaryTree (Finset.Icc 1 3)) =
    MathlibExt.Combinatorics.Horton.fork
      (MathlibExt.Combinatorics.Horton.fork MathlibExt.Combinatorics.Horton.leaf
        MathlibExt.Combinatorics.Horton.leaf)
      MathlibExt.Combinatorics.Horton.leaf :=
  (unlabelledShape_mk _).trans rfl

end DomainsTest.Biology.Phylogenetics.MarkovBranchingTreeShapes
