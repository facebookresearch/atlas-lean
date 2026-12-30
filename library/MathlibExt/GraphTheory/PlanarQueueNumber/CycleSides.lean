/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.CycleFilling
public import Mathlib.Combinatorics.SimpleGraph.Matching

/-! # Even subgraphs of a simple cycle and connectivity of the two sides -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph Relation

private theorem even_cycles {V : Type*} {K : SimpleGraph V} (h : K.IsCycles) : EvenDegrees K := by
  intro v
  by_cases hn : (K.neighborSet v).Nonempty
  · have he := h hn
    change Even (K.neighborSet v).ncard
    rw [he]; decide
  · change Even (K.neighborSet v).ncard
    rw [Set.not_nonempty_iff_eq_empty.mp hn,Set.ncard_empty]; decide

private theorem full_at {V : Type*} [Finite V] {L K : SimpleGraph V} (hle : L ≤ K) (hK : K.IsCycles)
    (hL : EvenDegrees L) {v : V} (hn : (L.neighborSet v).Nonempty) : L.neighborSet v = K.neighborSet
      v := by
  have hsub : L.neighborSet v ⊆ K.neighborSet v := fun _ h => hle h
  have hpos := (Set.ncard_pos (Set.toFinite _)).mpr hn
  have hk := hK (hn.mono hsub)
  have hev : Even (L.neighborSet v).ncard := hL v
  apply Set.eq_of_subset_of_ncard_le hsub
  obtain ⟨m,hm⟩ := hev
  omega

/-- **Even subgraphs of a cycle.** An even subgraph of the edge graph of a simple cycle is empty
or is the whole cycle. -/
public theorem even_subgraph_of_cycle {V : Type*} [Finite V] {G L : SimpleGraph V} {r : V}
    {p : G.Walk r r} (hp : p.IsCycle) (hle : L ≤ p.toSubgraph.spanningCoe) (he : EvenDegrees L) :
    L = ⊥ ∨ L = p.toSubgraph.spanningCoe := by
  classical
  by_cases hem : L = ⊥
  · exact Or.inl hem
  right
  obtain ⟨a,b,hab⟩ : ∃ u v, L.Adj u v := by
    by_contra! hall
    exact hem (eq_bot_iff_forall_not_adj.mpr hall)
  let K := p.toSubgraph.spanningCoe
  have hc := hp.isCycles_spanningCoe_toSubgraph
  have hm (x y : V) (hx : (L.neighborSet x).Nonempty) (hxy : K.Adj x y) : L.Adj x y :=
    (show y ∈ L.neighborSet x from (full_at hle hc he hx).symm ▸ hxy)
  have move {u v : V} (w : K.Walk u v) : (L.neighborSet u).Nonempty → (L.neighborSet v).Nonempty :=
    by
    induction w with
    | nil => exact id
    | cons h _ ih => exact fun hn => ih ⟨_,(hm _ _ hn h).symm⟩
  apply le_antisymm hle
  intro x y hxy
  have ha : a ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert (hle hab)
  have hx : x ∈ p.toSubgraph.verts := p.toSubgraph.edge_vert hxy
  let embed : p.toSubgraph.coe →g K := ⟨fun z => z.val,fun h => h⟩
  obtain ⟨w⟩ := (p.toSubgraph_connected (⟨a,ha⟩ : p.toSubgraph.verts) ⟨x,hx⟩).map embed
  exact hm x y (move w ⟨b,hab⟩) hxy

/-- **Unique bounded cycle filling.** In a finite, maximal crossing-free drawing in general
position, every simple cycle is the edge boundary of exactly one set of faces that excludes the
exterior. -/
public theorem existsUnique_cycle_filling {V : Type*} [Finite V] [DecidableEq V] {f : V → ℝ × ℝ}
    {G : SimpleGraph V} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {r : V} {p : G.Walk r r} (hp : p.IsCycle) : ∃! S : Set (Option (Cell G f)),
    none ∉ S ∧ edgeCut S = p.toSubgraph.spanningCoe := by
  let finiteV : Fintype V := Fintype.ofFinite V
  exact existsUnique_face_set hgp hm p.toSubgraph.spanningCoe_le
    (even_cycles hp.isCycles_spanningCoe_toSubgraph)

private theorem edgeCut_empty {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ} :
    edgeCut (∅ : Set (Option (Cell G f))) = ⊥ := eq_bot_iff_forall_not_adj.mpr (by simp [edgeCut])

private theorem edgeCut_compl {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S : Set (Option (Cell G f))) : edgeCut Sᶜ = edgeCut S := by
  classical
  ext
  simp [edgeCut]
  tauto

/-- **Dual step within one side.** Dual steps that do not cross the cut of $S$; the endpoints are
on the same side. -/
@[expose] public def sameSideStep {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S : Set (Option (Cell G f))) (x y : Option (Cell G f)) : Prop :=
  Dual.step (dartLeft f) (dartRight f) x y ∧ (x ∈ S ↔ y ∈ S)

private theorem reachable_cut_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S : Set (Option (Cell G f))) (x : Option (Cell G f)) :
    edgeCut {t | ReflTransGen (sameSideStep S) x t} ≤ edgeCut S := by
  intro u v h
  refine ⟨h.1,fun he => h.2 ?_⟩
  let d : G.Dart := ⟨(u,v),h.1⟩
  exact ⟨fun r => r.tail ⟨⟨d,Or.inl ⟨rfl,rfl⟩⟩,he⟩, fun r => r.tail ⟨⟨d,Or.inr ⟨rfl,rfl⟩⟩,he.symm⟩⟩

/-- **Connectivity on either side of a cycle.** In a finite, separated drawing in general
position, let $S$ be a face set that excludes the exterior and whose primal edge boundary is a
simple cycle. Any two faces in $S$, or any two in its complement, can be joined by dual steps
without crossing the cycle. On the complementary side, either endpoint may be the exterior. -/
public theorem connected_sides_of_cycle {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {S : Set (Option (Cell G f))}
    (hS : none ∉ S) {r : V} {p : G.Walk r r} (hp : p.IsCycle)
      (he : edgeCut S = p.toSubgraph.spanningCoe)
    {x y : Option (Cell G f)} (hxy : x ∈ S ↔ y ∈ S) : ReflTransGen (sameSideStep S) x y := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let R := {t | ReflTransGen (sameSideStep S) x t}
  have hx : x ∈ R := ReflTransGen.refl
  by_contra hy
  change y ∉ R at hy
  have hle : edgeCut R ≤ p.toSubgraph.spanningCoe := he ▸ reachable_cut_le S x
  have alternatives (A : Set (Option (Cell G f))) (hn : none ∉ A)
    (hle : edgeCut A ≤ p.toSubgraph.spanningCoe) :
      A = ∅ ∨ A = S := by
    rcases even_subgraph_of_cycle hp hle (even_faceCut hs hgp hn) with h | h
    · exact Or.inl (edgeCut_injective hs hgp hn (notMem_empty _) (h.trans edgeCut_empty.symm))
    · exact Or.inr (edgeCut_injective hs hgp hn hS (h.trans he.symm))
  by_cases hnone : none ∈ R
  · rcases alternatives Rᶜ (by simpa using hnone) (edgeCut_compl R ▸ hle) with h | h
    · exact (notMem_empty y) (h ▸ (show y ∈ Rᶜ from hy))
    · exact (show x ∉ Rᶜ from fun hn => hn hx) (h ▸ hxy.mpr (h ▸ (show y ∈ Rᶜ from hy)))
  · rcases alternatives R hnone hle with h | h
    · exact (notMem_empty x) (h ▸ hx)
    · exact hy (h ▸ hxy.mp (h ▸ hx))

end PlanarQueueNumber.Geometry.Faces
