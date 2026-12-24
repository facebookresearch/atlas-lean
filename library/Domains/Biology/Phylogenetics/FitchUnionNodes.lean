/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.PairwiseHomoplasy
public import MathlibExt.Combinatorics.Enumerative.PlaneTreeAddress

/-!
# Union nodes of Fitch's algorithm

The first phase of Fitch's algorithm gives each node of a rooted binary tree a set of states: a
leaf gets the state of its label, and a node whose two children got the sets `A` and `B` gets
`A ∩ B` when the two sets meet and `A ∪ B` otherwise. This module defines, on the planar drawings
`PlaneTree` with the unit-cost trees `unitTree` of
`Domains.Biology.Phylogenetics.PairwiseHomoplasy`, the set of states at the node with a given
address and the set of the nodes where a union is taken, and proves that the count of Fitch's
algorithm is the number of these nodes.

## Main definitions

* `fitchSetAt`: the set of states that the first phase gives the node with a given address.
* `fitchUnionNodes`: the addresses of the nodes where the first phase takes a union.

## Main results

* `fitch_score_eq_card_fitchUnionNodes`: the count of Fitch's algorithm is the number of union
  nodes.

## References

* [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in
  phylogenetics*][wicke2020persistent]
-/

public section

namespace Domains.Biology.Phylogenetics.FitchUnionNodes

open Cslib.Bioinformatics.Phylogenetics Parsimony
open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.PairwiseHomoplasyWanted (unitTree)

variable {N : ℕ} {S : Type*} [DecidableEq S]

/-- **Fitch set at a node.** Let $t$ be a planar rooted binary tree whose leaves are labeled by
elements of $X = \{0, \dots, n - 1\}$, let $f : X \to S$ be a character, and let $p$ be the
address of a node of $t$, its path from the root (`false` for left, `true` for right). This is the
set of states that the first phase of Fitch's algorithm gives that node: the set that Fitch's
algorithm returns for $f$ on the subtree of $t$ rooted there. It is empty when $t$ has no node
with address $p$.

Source: introduced here, for the state sets of the first phase of Fitch's algorithm in
[K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Section 2, pp. 5–6)][wicke2020persistent], which describes it on rooted binary phylogenetic
trees whose leaves carry each taxon exactly once. -/
def fitchSetAt (f : Fin N → S) (t : PlaneTree (Fin N)) (p : List Bool) : Finset S :=
  match t.subtreeAt p with
  | some s => (fitch f (unitTree (S := S) s)).1
  | none => ∅

/-- **Union nodes of Fitch's algorithm.** Let $t$ be a planar rooted binary tree whose leaves are
labeled by elements of $X = \{0, \dots, n - 1\}$ and let $f : X \to S$ be a character. These are
the addresses of the internal nodes of $t$ whose two children have disjoint Fitch sets
(`fitchSetAt`), the nodes where the first phase of Fitch's algorithm takes the union of the two
sets.

Source: introduced here, for the $\{0, 1\}$ union nodes of [K. Wicke and M. Fischer,
*Combinatorial views on persistent characters in phylogenetics*
(Section 2, p. 6)][wicke2020persistent], which are defined there for binary characters as the
nodes that receive $\{0, 1\}$ as the union of $\{0\}$ and $\{1\}$. -/
def fitchUnionNodes (f : Fin N → S) (t : PlaneTree (Fin N)) : Finset (List Bool) :=
  t.internalNodes.filter fun p =>
    Disjoint (fitchSetAt f t (p ++ [false])) (fitchSetAt f t (p ++ [true]))

private theorem fitch_unitTree_leaf (f : Fin N → S) (a : Fin N) :
    fitch f (unitTree (S := S) (.leaf a)) = ({f a}, 0) :=
  rfl

private theorem fitch_unitTree_node (f : Fin N → S) (l r : PlaneTree (Fin N)) :
    fitch f (unitTree (S := S) (.node l r)) =
      if ((fitch f (unitTree (S := S) l)).1 ∩ (fitch f (unitTree (S := S) r)).1).Nonempty then
        ((fitch f (unitTree (S := S) l)).1 ∩ (fitch f (unitTree (S := S) r)).1,
          (fitch f (unitTree (S := S) l)).2 + (fitch f (unitTree (S := S) r)).2)
      else
        ((fitch f (unitTree (S := S) l)).1 ∪ (fitch f (unitTree (S := S) r)).1,
          (fitch f (unitTree (S := S) l)).2 + (fitch f (unitTree (S := S) r)).2 + 1) :=
  rfl

/-- **Fitch sets are nonempty.** Let $t$ be a planar rooted binary tree whose leaves are labeled by
elements of $X = \{0, \dots, n - 1\}$ and let $f : X \to S$ be a character. The set that Fitch's
algorithm returns for $f$ on $t$ is nonempty.

Source: derived here. -/
theorem fitch_nonempty (f : Fin N → S) :
    ∀ t : PlaneTree (Fin N), (fitch f (unitTree (S := S) t)).1.Nonempty
  | .leaf _ => Finset.singleton_nonempty _
  | .node l r => by
    rw [fitch_unitTree_node]
    split_ifs with h
    · exact h
    · exact Finset.Nonempty.mono Finset.subset_union_left (fitch_nonempty f l)

-- The definition of `fitchSetAt`.
theorem fitchSetAt_def (f : Fin N → S) (t : PlaneTree (Fin N)) (p : List Bool) :
    fitchSetAt f t p = (t.subtreeAt p).elim ∅ fun s => (fitch f (unitTree (S := S) s)).1 := by
  rw [fitchSetAt]
  cases t.subtreeAt p <;> rfl

-- The definition of `fitchUnionNodes`.
theorem fitchUnionNodes_def (f : Fin N → S) (t : PlaneTree (Fin N)) :
    fitchUnionNodes f t = t.internalNodes.filter fun p =>
      Disjoint (fitchSetAt f t (p ++ [false])) (fitchSetAt f t (p ++ [true])) := by
  rw [fitchUnionNodes]

theorem fitchSetAt_nil (f : Fin N → S) (t : PlaneTree (Fin N)) :
    fitchSetAt f t [] = (fitch f (unitTree (S := S) t)).1 := by
  cases t <;> rfl

theorem fitchSetAt_cons (f : Fin N → S) (l r : PlaneTree (Fin N)) (b : Bool) (p : List Bool) :
    fitchSetAt f (.node l r) (b :: p) = fitchSetAt f (cond b r l) p := by
  cases b <;> rfl

theorem fitchUnionNodes_leaf (f : Fin N → S) (a : Fin N) : fitchUnionNodes f (.leaf a) = ∅ := by
  rw [fitchUnionNodes]
  rfl

theorem nil_mem_fitchUnionNodes (f : Fin N → S) (l r : PlaneTree (Fin N)) :
    [] ∈ fitchUnionNodes f (.node l r) ↔
      Disjoint (fitch f (unitTree (S := S) l)).1 (fitch f (unitTree (S := S) r)).1 := by
  simp only [fitchUnionNodes, Finset.mem_filter, List.nil_append, fitchSetAt_cons, Bool.cond_false,
    Bool.cond_true, fitchSetAt_nil]
  exact and_iff_right (PlaneTree.nil_mem_internalNodes_node l r)

theorem cons_mem_fitchUnionNodes (f : Fin N → S) (l r : PlaneTree (Fin N)) (b : Bool)
    (p : List Bool) :
    b :: p ∈ fitchUnionNodes f (.node l r) ↔ p ∈ fitchUnionNodes f (cond b r l) := by
  cases b <;>
    simp [fitchUnionNodes, fitchSetAt_cons, PlaneTree.cons_mem_internalNodes_node_false,
      PlaneTree.cons_mem_internalNodes_node_true]

/-- **Fitch's count is the number of union nodes.** Let $t$ be a planar rooted binary tree whose
leaves are labeled by elements of $X = \{0, \dots, n - 1\}$ and let $f : X \to S$ be a character.
The number of changes that Fitch's algorithm counts for $f$ on $t$ is the number of nodes of $t$
where its first phase takes the union of the sets of the two children.

Source: [K. Wicke and M. Fischer, *Combinatorial views on persistent characters in phylogenetics*
(Section 2, p. 6)][wicke2020persistent], which notes it on rooted binary phylogenetic trees whose
leaves carry each taxon exactly once; other leaf labelings are derived here. -/
theorem fitch_score_eq_card_fitchUnionNodes (f : Fin N → S) :
    ∀ t : PlaneTree (Fin N), (fitch f (unitTree (S := S) t)).2 = (fitchUnionNodes f t).card
  | .leaf _ => rfl
  | .node l r => by
    have hU : fitchUnionNodes f (.node l r) =
        (if Disjoint (fitch f (unitTree (S := S) l)).1 (fitch f (unitTree (S := S) r)).1
          then {[]} else ∅) ∪
        ((fitchUnionNodes f l).map ⟨List.cons false, List.cons_injective⟩ ∪
          (fitchUnionNodes f r).map ⟨List.cons true, List.cons_injective⟩) := by
      ext p
      rcases p with _ | ⟨b, p⟩
      · rw [nil_mem_fitchUnionNodes]
        split_ifs with h <;> simp [h]
      · rw [cons_mem_fitchUnionNodes]
        cases b <;> split_ifs <;> simp
    have hdisj : Disjoint ((fitchUnionNodes f l).map ⟨List.cons false, List.cons_injective⟩)
        ((fitchUnionNodes f r).map ⟨List.cons true, List.cons_injective⟩) := by
      rw [Finset.disjoint_left]
      simp
    have hroot : Disjoint
        (if Disjoint (fitch f (unitTree (S := S) l)).1 (fitch f (unitTree (S := S) r)).1
          then ({[]} : Finset (List Bool)) else ∅)
        ((fitchUnionNodes f l).map ⟨List.cons false, List.cons_injective⟩ ∪
          (fitchUnionNodes f r).map ⟨List.cons true, List.cons_injective⟩) := by
      split_ifs <;> simp
    rw [hU, Finset.card_union_of_disjoint hroot, Finset.card_union_of_disjoint hdisj,
      Finset.card_map, Finset.card_map, fitch_unitTree_node,
      ← fitch_score_eq_card_fitchUnionNodes f l, ← fitch_score_eq_card_fitchUnionNodes f r]
    by_cases h : ((fitch f (unitTree (S := S) l)).1 ∩ (fitch f (unitTree (S := S) r)).1).Nonempty
    · have hd : ¬ Disjoint (fitch f (unitTree (S := S) l)).1 (fitch f (unitTree (S := S) r)).1 :=
        Finset.not_disjoint_iff_nonempty_inter.mpr h
      simp [h, hd]
    · have hd : Disjoint (fitch f (unitTree (S := S) l)).1 (fitch f (unitTree (S := S) r)).1 :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h)
      simp only [h, hd, ↓reduceIte, Finset.card_singleton]
      omega

end Domains.Biology.Phylogenetics.FitchUnionNodes
