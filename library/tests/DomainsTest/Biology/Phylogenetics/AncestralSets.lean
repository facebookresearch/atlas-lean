/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Phylogenetics.AncestralSets

/-! # Tests for ancestral sets of phylogenetic networks -/

open Relation
open Domains.Biology.Phylogenetics.AncestralSets

namespace DomainsTest.Biology.Phylogenetics.AncestralSets

/-- A digraph on $\{0, \dots, n - 1\}$ whose arcs go from smaller to larger vertices is
acyclic. -/
theorem isAcyclic_of_lt {n : ℕ} {G : Digraph (Fin n)} (h : ∀ u v, G.Adj u v → u < v) :
    G.IsAcyclic := by
  intro v hv
  have key : ∀ {u w : Fin n}, TransGen G.Adj u w → u < w := by
    intro u w huw
    induction huw with
    | single h' => exact h _ _ h'
    | tail _ h' ih => exact ih.trans (h _ _ h')
  exact lt_irrefl v (key hv)

/-- The cherry on three vertices: the root $0$ with the two leaves $1$ and $2$. -/
def cherryNet : Digraph (Fin 3) where
  Adj u v := (u, v) ∈ ([(0, 1), (0, 2)] : List (Fin 3 × Fin 3))

instance : DecidableRel cherryNet.Adj := fun u v => by
  unfold cherryNet
  infer_instance

/-- The cherry on three vertices is a phylogenetic network on $\{1, 2\}$ with root $0$. -/
theorem cherryNet_isNetwork : IsNetwork cherryNet 0 {1, 2} where
  isAcyclic := isAcyclic_of_lt (by decide)
  parentsOf_root := by decide
  card_children_root := by decide
  mem_iff := by decide
  card_parentsOf_of_mem := by decide
  isTreeVertex_or_isReticulation := by decide

/-- The two leaves of the cherry have equal ancestral sets. -/
example : ancestralSet cherryNet {1, 2} 1 = ancestralSet cherryNet {1, 2} 2 :=
  (isCherry_iff cherryNet cherryNet_isNetwork (by decide) (by decide) (by decide)).1
    ⟨by decide, by decide, by decide, 0, by decide, by decide⟩

-- The network with arcs `0 → 1`, `0 → 3`, `1 → 2`, `1 → 3` and `3 → 4`: the reticulation `3` has
-- the root `0` and the tree vertex `1` as parents.
@[nolint docBlame]
def rootGrandparentNet : Digraph (Fin 5) where
  Adj u v := (u, v) ∈ ([(0, 1), (0, 3), (1, 2), (1, 3), (3, 4)] : List (Fin 5 × Fin 5))

instance : DecidableRel rootGrandparentNet.Adj := fun u v => by
  unfold rootGrandparentNet
  infer_instance

-- It is a binary phylogenetic network on `{2, 4}` with root `0`.
@[nolint docBlame]
theorem rootGrandparentNet_isNetwork : IsNetwork rootGrandparentNet 0 {2, 4} where
  isAcyclic := isAcyclic_of_lt (by decide)
  parentsOf_root := by decide
  card_children_root := by decide
  mem_iff := by decide
  card_parentsOf_of_mem := by decide
  isTreeVertex_or_isReticulation := by decide

-- `{2, 4}` is a reticulated cherry with reticulation leaf `4`, whose grandparents are the root
-- and a tree vertex, and the three conditions on ancestral sets hold.
example :
    ancestralSet rootGrandparentNet {2, 4} 2 ⊂ ancestralSet rootGrandparentNet {2, 4} 4 ∧
      (¬ ∃ x ∈ ({2, 4} : Finset (Fin 5)), x ≠ 4 ∧
        ancestralSet rootGrandparentNet {2, 4} 2 ⊂ ancestralSet rootGrandparentNet {2, 4} x) ∧
      ∃! v, v ∈ ancestralSet rootGrandparentNet {2, 4} 4 ∧
        ∀ x ∈ ({2, 4} : Finset (Fin 5)), x ≠ 4 → v ∉ ancestralSet rootGrandparentNet {2, 4} x :=
  (isReticulatedCherry_iff rootGrandparentNet rootGrandparentNet_isNetwork (by decide)
    (by decide) (by decide)).1
    ⟨⟨by decide, by decide, by decide, 1, 3, by decide, by decide, by decide, by decide⟩,
      by decide⟩

-- Its root `0`, a grandparent of `4`, is not a tree vertex.
example : ¬ IsTreeVertex rootGrandparentNet 0 := by
  decide

/-- In the network of Fig. 2, the ancestral set of $x_2$ lies in that of $x_4$, since $x_4$ is
reachable from the parent $v_4$ of $x_2$. -/
example : ancestralSet figTwo {7, 8, 9, 10} 8 ⊆ ancestralSet figTwo {7, 8, 9, 10} 10 :=
  (ancestralSet_subset_iff figTwo figTwo_isReticulatedCherry.1.1 (by decide)
    (by decide : figTwo.Adj 3 8)).2
    (ReflTransGen.head (by decide : figTwo.Adj 3 5)
      (ReflTransGen.head (by decide : figTwo.Adj 5 6) (.single (by decide))))

/-- In the network of Fig. 2, the leaves $x_1$ and $x_2$ do not form a cherry. -/
example : ancestralSet figTwo {7, 8, 9, 10} 7 ≠ ancestralSet figTwo {7, 8, 9, 10} 8 := by
  intro h
  obtain ⟨-, -, -, p, hp7, hp8⟩ :=
    (isCherry_iff figTwo figTwo_isReticulatedCherry.1.1 (by decide) (by decide) (by decide)).2 h
  revert p
  decide

end DomainsTest.Biology.Phylogenetics.AncestralSets
