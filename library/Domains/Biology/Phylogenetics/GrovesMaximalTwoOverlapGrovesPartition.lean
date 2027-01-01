/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.Groves
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-!
# The partition of a database into maximal 2-overlap groves

A subfamily of a finite database `D` is a 2-overlap grove if and only if the 2-overlap graph of
`D` induces a connected graph on it. A connected subfamily to which no single member of `D` can be
added while retaining connectivity is therefore the vertex set of a connected component: a walk
leaving the subfamily would cross an edge whose far end could be added. The connected components
partition the vertices, hence the maximal 2-overlap groves partition `D`.

## Main results

* `Domains.Biology.Phylogenetics.Groves.maximalTwoOverlapGroves_partition`: every finite database
  has a partition whose blocks are its maximal 2-overlap groves, and these are the vertex sets of
  the connected components of its 2-overlap graph.

## References

* [M. Fischer, *Mathematical aspects of phylogenetic groves*
  (§3.5)][fischer2011groves] (not read; unverified).
-/

namespace Domains.Biology.Phylogenetics.Groves

variable {α : Type*} [DecidableEq α]

/-- A subfamily `S` of `D` is a 2-overlap grove if and only if the 2-overlap graph of `D`
induces a connected graph on the members of `S`. -/
private lemma isTwoOverlapGrove_iff_induce {D S : Finset (Finset α)} (hS : S ⊆ D) :
    IsTwoOverlapGrove S ↔ ((twoOverlapGraph D).induce {X : D | X.val ∈ S}).Connected := by
  let e : twoOverlapGraph S ≃g (twoOverlapGraph D).induce {X : D | X.val ∈ S} :=
    { toFun X := ⟨⟨X.val, hS X.2⟩, X.2⟩
      invFun Y := ⟨Y.val.val, Y.2⟩
      left_inv _ := rfl
      right_inv _ := rfl
      map_rel_iff' := by simp [twoOverlapGraph_adj] }
  rw [isTwoOverlapGrove_iff, e.connected_iff]

/-- The maximal 2-overlap groves in `D` are the vertex sets of the connected components of its
2-overlap graph. -/
private lemma isMaximalGrove_iff_exists_component {D S : Finset (Finset α)} :
    IsMaximalGrove IsTwoOverlapGrove D S ↔
      ∃ C : (twoOverlapGraph D).ConnectedComponent,
        (S : Set (Finset α)) = Subtype.val '' C.supp := by
  rw [isMaximalGrove_iff]
  constructor
  · rintro ⟨hS, hconn, hmax⟩
    rw [isTwoOverlapGrove_iff_induce hS] at hconn
    obtain ⟨v, hv⟩ := hconn.nonempty
    refine ⟨(twoOverlapGraph D).connectedComponentMk v, Set.Subset.antisymm ?_ ?_⟩
    · intro X hX
      refine ⟨⟨X, hS hX⟩, SimpleGraph.ConnectedComponent.sound ?_, rfl⟩
      exact (hconn.preconnected ⟨⟨X, hS hX⟩, hX⟩ ⟨v, hv⟩).map
        (SimpleGraph.Embedding.induce {X : D | X.val ∈ S}).toHom
    · rintro _ ⟨u, hu, rfl⟩
      by_contra huS
      -- A walk from `v` to `u` leaves `S` along an edge, whose far end can be added to `S`.
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact hu.symm
      obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {X : D | X.val ∈ S} hv huS
      refine hmax d.snd.val d.snd.2 hd₂ ?_
      have hins : {X : D | X.val ∈ insert d.snd.val S} = {X : D | X.val ∈ S} ∪ {d.snd} := by
        ext X
        simp
      rw [isTwoOverlapGrove_iff_induce (Finset.insert_subset d.snd.2 hS), hins]
      exact SimpleGraph.connected_induce_union hconn.preconnected
        SimpleGraph.Preconnected.of_subsingleton hd₁ rfl d.adj
  · rintro ⟨C, hC⟩
    have hS : S ⊆ D := by
      intro X hX
      obtain ⟨Y, -, rfl⟩ := hC.subset hX
      exact Y.2
    have hsupp : {X : D | X.val ∈ S} = C.supp := by
      ext X
      rw [Set.mem_ofPred_eq, ← Finset.mem_coe, hC, Subtype.val_injective.mem_set_image]
    have hmax := C.maximal_connected_induce_supp
    refine ⟨hS, ?_, fun X hXD hXS hX => hXS ?_⟩
    · rw [isTwoOverlapGrove_iff_induce hS, hsupp]
      exact hmax.prop
    · rw [isTwoOverlapGrove_iff_induce (Finset.insert_subset hXD hS)] at hX
      have hle := hmax.le_of_ge hX fun Y hY =>
        Finset.mem_insert_of_mem (show Y ∈ {X : D | X.val ∈ S} from hsupp ▸ hY)
      have hmem : (⟨X, hXD⟩ : D) ∈ C.supp := hle (Finset.mem_insert_self X S)
      exact show (⟨X, hXD⟩ : D) ∈ {X : D | X.val ∈ S} from hsupp ▸ hmem

/-- Every finite database is partitioned by its maximal 2-overlap groves. The blocks are
exactly the vertex sets of its 2-overlap graph's connected components, including singleton
components. The empty database has the empty partition.

Source: [M. Fischer, *Mathematical aspects of phylogenetic groves*
(§3.5, Theorem 3.18 and paragraph after its proof)][fischer2011groves] (not read; unverified). -/
public theorem maximalTwoOverlapGroves_partition (D : Finset (Finset α)) :
    ∃ π : Finpartition D,
      (∀ S, S ∈ π.parts ↔ IsMaximalGrove IsTwoOverlapGrove D S) ∧
      ∀ S : Finset (Finset α), S ∈ π.parts ↔
        ∃ C : (twoOverlapGraph D).ConnectedComponent, (S : Set (Finset α)) = Subtype.val '' C.supp
    := by
  classical
  have hparts (S : Finset (Finset α)) :
      S ∈ {T ∈ D.powerset | IsMaximalGrove IsTwoOverlapGrove D T} ↔
        IsMaximalGrove IsTwoOverlapGrove D S := by
    rw [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
    exact fun h => (isMaximalGrove_iff.mp h).1
  refine ⟨.ofExistsUnique {T ∈ D.powerset | IsMaximalGrove IsTwoOverlapGrove D T}
    (fun S hS => (isMaximalGrove_iff.mp ((hparts S).mp hS)).1) (fun X hX => ?_) fun h => ?_,
    hparts, fun S => (hparts S).trans isMaximalGrove_iff_exists_component⟩
  · let C := (twoOverlapGraph D).connectedComponentMk ⟨X, hX⟩
    have hfin : (Subtype.val '' C.supp).Finite := Set.toFinite _
    refine ⟨hfin.toFinset, ⟨(hparts _).mpr (isMaximalGrove_iff_exists_component.mpr
      ⟨C, hfin.coe_toFinset⟩), hfin.mem_toFinset.mpr ⟨⟨X, hX⟩, rfl, rfl⟩⟩, ?_⟩
    rintro T ⟨hT, hXT⟩
    obtain ⟨C', hC'⟩ := isMaximalGrove_iff_exists_component.mp ((hparts T).mp hT)
    obtain ⟨Y, hY, rfl⟩ := hC'.subset hXT
    obtain rfl : C = C' := hY
    exact Finset.coe_injective (hC'.trans hfin.coe_toFinset.symm)
  · obtain ⟨C, hC⟩ := isMaximalGrove_iff_exists_component.mp ((hparts ∅).mp h)
    obtain ⟨Y, hY⟩ := C.nonempty_supp
    exact Finset.notMem_empty Y.val (hC.superset ⟨Y, hY, rfl⟩)

end Domains.Biology.Phylogenetics.Groves
