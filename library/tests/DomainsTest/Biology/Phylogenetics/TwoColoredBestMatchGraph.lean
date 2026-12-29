/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph
import Mathlib.Tactic.FinCases

/-!
# Tests for umbrella vertices, support sets and support leaves

These tests use the example the source gives after its Lemma 9: the tree with leaves $0$, $1$, $2$
in which $0$ and $1$ form a cherry, coloured $0$, $1$, $0$. Its best match graph has the arcs
$0 \to 1$, $1 \to 0$ and $2 \to 1$; this tree is its least resolved tree. The umbrella vertices are
$0$ and $2$, the support set is $\{2\}$, and so is the set of support leaves of the root; the
graph is connected.

## Main results

* `DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph.cherry_leastResolved`
* `DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph.cherry_umbrellaVertices`
* `DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph.cherry_isSupportSet`
* `DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph.cherry_supportLeaves`
* `DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph.cherry_connected`

## References

* [D. Schaller, M. Geiß, M. Hellmuth and P. F. Stadler, *Least resolved trees for two-colored best
  match graphs* (arXiv:2101.07000v1, the example after Lemma 9)][schaller2021leastresolved]
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open WantedExt.Biology.AhoTreeCharacterizationWanted
open Domains.Biology.Phylogenetics.TwoColoredBestMatchGraph

/-- The colouring of the example: leaves $0$ and $2$ get colour $0$, leaf $1$ gets colour $1$. -/
def colour (x : Fin 3) : Fin 2 := if x = 1 then 1 else 0

/-- The tree of the example, by its clusters: the root, the cherry $\{0, 1\}$ and the leaves. -/
def cherry : Finset (Finset (Fin 3)) := {Finset.univ, {0, 1}, {0}, {1}, {2}}

/-- The best match graph of the example, with the arcs $0 \to 1$, $1 \to 0$ and $2 \to 1$. -/
def arcs : Digraph (Fin 3) where
  Adj a b := (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1)

/-- The cherry tree is the least resolved tree of the example's best match graph. -/
theorem cherry_leastResolved : LeastResolved cherry arcs colour := by
  refine ⟨⟨by unfold IsHierarchy; decide, ?_⟩, ?_⟩
  · apply Digraph.ext
    funext a b
    apply propext
    fin_cases a <;> fin_cases b <;>
      simp [bestMatchGraph, lcaCluster, cherry, arcs, colour, Finset.subset_iff]
    -- Only the pair `1`, `2` is left: leaf `0` is closer to `1` than leaf `2` is.
    decide
  · intro C hC hcard hne heq
    simp only [cherry, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl
    · exact hne rfl
    · have hstar : cherry.erase {0, 1} = {Finset.univ, {0}, {1}, {2}} := by decide
      have h12 : (bestMatchGraph (cherry.erase {0, 1}) colour).Adj 1 2 := by
        rw [hstar]
        simp [bestMatchGraph, lcaCluster, colour, Finset.subset_iff]
        decide
      rw [heq] at h12
      simp [arcs] at h12
    all_goals simp at hcard

/-- The umbrella vertices of the example are $0$ and $2$. -/
theorem cherry_umbrellaVertices : umbrellaVertices arcs colour = {0, 2} := by
  ext x
  fin_cases x <;> simp [umbrellaVertices, arcs, colour, Fin.forall_fin_succ]

/-- The support set of the example is $\{2\}$: leaf $0$ is an umbrella vertex, but its
in-neighbour $1$ is not. -/
theorem cherry_isSupportSet : IsSupportSet arcs colour {2} := by
  rw [IsSupportSet, cherry_umbrellaVertices]
  refine ⟨⟨by simp, fun x hx y hy => ?_⟩, fun B hB _ x hx => ?_⟩
  · rw [Set.mem_singleton_iff] at hx
    subst hx
    fin_cases y <;> simp [arcs] at hy
  · have hU := hB.1 hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hU ⊢
    rcases hU with rfl | rfl
    · have h1 := hB.1 (hB.2 0 hx 1 (by simp [arcs]))
      simp at h1
    · rfl

/-- The support leaves of the root of the cherry tree: only leaf $2$ hangs from the root. -/
theorem cherry_supportLeaves : supportLeaves cherry Finset.univ = {2} := by
  ext x
  fin_cases x <;> simp [supportLeaves, cherry] <;> decide

/-- The example's best match graph is connected: leaves $0$ and $2$ both have an arc to leaf $1$. -/
theorem cherry_connected : (SimpleGraph.fromRel arcs.Adj).Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨1, fun x => ?_⟩
  fin_cases x
  · exact SimpleGraph.Adj.reachable (by simp [arcs])
  · rfl
  · exact SimpleGraph.Adj.reachable (by simp [arcs])

end DomainsTest.Biology.Phylogenetics.TwoColoredBestMatchGraph
