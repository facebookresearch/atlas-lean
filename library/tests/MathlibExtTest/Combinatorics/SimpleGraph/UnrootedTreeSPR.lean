/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.UnrootedTreeSPR
import MathlibExtTest.Combinatorics.Enumerative.UnrootedBinaryTreeCount

/-!
# Tests for unrooted subtree prune and regraft
-/

open MathlibExt.Biology.Phylogenetics.UnrootedTreeCount
open MathlibExtTest.Biology.Phylogenetics.UnrootedTreeCount (starGraph starGraph_adj starLabel)
open MathlibExtTest.Biology.Phylogenetics.UnrootedTreeCount renaming star → starTree

private def replaceCenter (i : Fin 4) : {z : Option (Fin 4) // z ≠ some 3} :=
  if h : i = 3 then ⟨none, by simp⟩ else ⟨some i, by simpa⟩

private noncomputable def replaceCenterEquiv : Fin 4 ≃ {z : Option (Fin 4) // z ≠ some 3} :=
  Equiv.ofBijective replaceCenter (by decide)

-- Prune leaf `0` and regraft it on the edge from the center `3` to leaf `1`.
-- The edge being subdivided can be incident to the vertex being suppressed.
example : starTree.IsSPRStep starTree := by
  let regrafted : SimpleGraph (Option (Fin 4)) :=
    ((starGraph.deleteEdges {s(3, 0)}).deleteEdges {s(3, 1)}).map Function.Embedding.some ⊔
      SimpleGraph.fromEdgeSet {s(some 3, none), s(some 1, none), s(some 0, none)}
  refine ⟨(3 : Fin 4), (0 : Fin 4), (3 : Fin 4), (1 : Fin 4), ?_, ?_, .rfl, none,
    some (2 : Fin 4), by simp, ?_, starTree, replaceCenterEquiv, ?_, ?_,
    ⟨SimpleGraph.Iso.refl, fun _ => rfl⟩⟩
  · change starGraph.Adj 3 0
    exact (starGraph_adj _ _).2 (by decide)
  · change (starGraph.deleteEdges {s(3, 0)}).Adj 3 1
    simp [starGraph_adj]
  · have h (z : Option (Fin 4)) : regrafted.Adj (some 3) z ↔ z = none ∨ z = some 2 := by
      cases z with
      | none => simp [regrafted, SimpleGraph.fromEdgeSet_adj, Function.Embedding.some_apply]
      | some z =>
        fin_cases z <;> simp [regrafted, starGraph_adj, SimpleGraph.fromEdgeSet_adj,
          SimpleGraph.map_adj', Function.Embedding.some_apply]
    exact Set.ext h
  · apply SimpleGraph.ext
    funext i j
    apply propext
    change starGraph.Adj (i : Fin 4) j ↔
      (regrafted ⊔ SimpleGraph.edge none (some 2)).Adj (replaceCenter i).val (replaceCenter j).val
    fin_cases i <;> fin_cases j <;>
      simp [regrafted, starGraph_adj, SimpleGraph.edge, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.map_adj', Function.Embedding.some_apply, replaceCenter]
  · intro x
    change (replaceCenterEquiv (starLabel x)).val = some (starLabel x : Fin 4)
    fin_cases x <;> rfl

-- In particular a tree consisting of a single edge admits no SPR move.
example {X : Type} (T T' : UnrootedBinaryTree X) (hleaf : ∀ u, T.G.degree u = 1) :
    ¬ T.IsSPRStep T' := by
  rintro ⟨u, v, a, b, huv, hab, hua, -⟩
  obtain ⟨w, -, unique⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp (hleaf u)
  have hcut : (T.G.deleteEdges {s(u, v)}).neighborSet u = ∅ := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff,
      Set.mem_empty_iff_false, iff_false]
    rintro ⟨huz, hne⟩
    exact hne (congrArg (fun t => s(u, t)) ((unique z huz).trans (unique v huv).symm))
  have : u = a := by
    by_contra hne
    exact SimpleGraph.not_reachable_of_neighborSet_left_eq_empty hne hcut hua
  subst a
  have : b ∈ (T.G.deleteEdges {s(u, v)}).neighborSet u := hab
  simp [hcut] at this

#print axioms UnrootedBinaryTree.IsSPRStep
