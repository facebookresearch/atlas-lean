/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

/-!
# Tests for reciprocal best match graphs

With pairwise different colours, every tree makes all leaves pairwise reciprocal best matches. So
two leaves of different colours joined by an edge form a reciprocal best match graph, while the
edgeless graph on them does not, although each of its two connected components, a single leaf, is
one: the example the source gives after its Theorem 3. Restricting the star tree on three leaves
to two of them gives the star tree on those two.

## Main results

* `DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph.eq_top_of_injective`
* `DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph.top_explained`
* `DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph.bot_not_explained`
* `DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph.bot_component_explained`

## References

* [M. Geiß, P. F. Stadler and M. Hellmuth, *Reciprocal Best Match Graphs* (arXiv:1903.07920v5,
  Section 5, the example after Theorem 3)][geiss2019reciprocal]
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph

open Cslib.Bioinformatics.Phylogenetics.Splits (IsHierarchy)
open Domains.Biology.Phylogenetics.ReciprocalBestMatchGraph

/-- With an injective colouring, the reciprocal best match graph of every family of clusters is
complete: a leaf is the only leaf of its colour, so it is a best match of every leaf of another
colour. -/
theorem eq_top_of_injective {α : Type*} [Fintype α] [DecidableEq α] {S : Type*}
    (H : Finset (Finset α)) {σ : α → S} (hσ : Function.Injective σ) :
    reciprocalBestMatchGraph H σ = ⊤ := by
  ext x y
  refine ⟨fun h => h.1, fun hxy => ⟨hxy, ⟨hσ.ne hxy, ?_⟩, ⟨hσ.ne hxy.symm, ?_⟩⟩⟩
  · intro z hz
    rw [hσ hz]
  · intro z hz
    rw [hσ hz]

/-- Two leaves of different colours joined by an edge form a reciprocal best match graph,
explained by the tree whose root has the two leaves as children. -/
theorem top_explained :
    IsReciprocalBestMatchGraph (⊤ : SimpleGraph (Fin 2)) id :=
  ⟨{Finset.univ, {0}, {1}}, by unfold IsHierarchy; decide,
    eq_top_of_injective _ Function.injective_id⟩

/-- The edgeless graph on two leaves of different colours is not a reciprocal best match graph. -/
theorem bot_not_explained :
    ¬ IsReciprocalBestMatchGraph (⊥ : SimpleGraph (Fin 2)) id := by
  rintro ⟨H, -, hH⟩
  have h01 : (reciprocalBestMatchGraph H id).Adj (0 : Fin 2) 1 := by
    rw [eq_top_of_injective H Function.injective_id]
    decide
  rw [hH] at h01
  exact h01

open Classical in
/-- Each connected component of the edgeless graph on two leaves is a single leaf, which is a
reciprocal best match graph, explained by the tree with that one leaf. -/
theorem bot_component_explained
    (c : (⊥ : SimpleGraph (Fin 2)).ConnectedComponent) :
    IsReciprocalBestMatchGraph ((⊥ : SimpleGraph (Fin 2)).induce c.supp)
      fun v : c.supp => (v : Fin 2) := by
  induction c using SimpleGraph.ConnectedComponent.ind with
  | h v =>
    have one : ∀ a b : ((⊥ : SimpleGraph (Fin 2)).connectedComponentMk v).supp, a = b := by
      rintro ⟨a, ha⟩ ⟨b, hb⟩
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq,
        SimpleGraph.reachable_bot] at ha hb
      exact Subtype.ext (ha.trans hb.symm)
    refine ⟨{Finset.univ}, ⟨Finset.mem_singleton_self _, ?_, ?_, ?_⟩, ?_⟩
    · intro C hC
      rw [Finset.mem_singleton.mp hC]
      exact ⟨⟨⟨v, SimpleGraph.ConnectedComponent.connectedComponentMk_mem⟩, Finset.mem_univ _⟩,
        subset_rfl⟩
    · intro x _
      rw [Finset.mem_singleton, Finset.eq_univ_iff_forall]
      intro y
      rw [one y x, Finset.mem_singleton]
    · intro C hC D hD
      left
      rw [Finset.mem_singleton.mp hC, Finset.mem_singleton.mp hD]
    · ext x y
      rw [one x y]
      simp

/-- Restricting the star tree on the leaves $0, 1, 2$ to the leaves other than $2$ gives the star
tree on the leaves $0$ and $1$. -/
example :
    restrictToLeaves ({Finset.univ, {0}, {1}, {2}} : Finset (Finset (Fin 3))) {x | x ≠ 2} =
      {Finset.univ, {⟨0, by decide⟩}, {⟨1, by decide⟩}} := by
  decide

end DomainsTest.Biology.Phylogenetics.ReciprocalBestMatchGraph
