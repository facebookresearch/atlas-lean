/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.FaceParity
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! # An edge boundary supported on a forest is zero -/

namespace PlanarQueueNumber

open SimpleGraph

private def componentNeighbors {V : Type*} {G : SimpleGraph V} (C : G.ConnectedComponent) (x : C) :
    C.toSimpleGraph.neighborSet x ≃ G.neighborSet x.val where
  toFun y := ⟨y.val.val, y.property⟩
  invFun y := ⟨⟨y.val, (C.mem_supp_congr_adj y.property).mp x.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Even forests are edgeless.** A finite acyclic graph whose vertices all have even degree has
no edges. -/
public theorem empty_of_acyclic_even {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj]
    (hG : G.IsAcyclic) (hdeg : ∀ v, Even (G.degree v)) : G = ⊥ := by
  classical
  apply eq_bot_iff_forall_not_adj.mpr
  intro u v huv
  let C := G.connectedComponentMk u
  have hu : u ∈ C.supp := rfl
  have hv := (C.mem_supp_congr_adj huv).mp hu
  let compVertices : Fintype C := Fintype.ofFinite C
  let compNontrivial : Nontrivial C := ⟨⟨⟨u, hu⟩, ⟨v, hv⟩, fun h => huv.ne (congrArg Subtype.val
    h)⟩⟩
  obtain ⟨w, hw⟩ := (hG.isTree_connectedComponent C).exists_vert_degree_one_of_nontrivial
  have hcard : C.toSimpleGraph.degree w = G.degree w.val := by
    rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      ← Nat.card_eq_fintype_card]
    exact Nat.card_congr (componentNeighbors C w)
  rw [hcard] at hw
  have hn := hdeg w.val
  rw [hw] at hn
  exact (by decide : ¬ Even (1 : ℕ)) hn

private noncomputable def incidence {V : Type*} [DecidableEq V] (v : V) (e : Sym2 V) : ZMod 2 :=
  if v ∈ e then 1 else 0

private theorem triangle_incidence {V : Type*} [DecidableEq V] (v : V) {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    incidence v s(a, b) + incidence v s(b, c) + incidence v s(c, a) = 0 := by
  have one_one : (1 : ZMod 2) + 1 = 0 := by decide
  by_cases ha : v = a <;> by_cases hb : v = b <;> by_cases hc : v = c <;>
    simp_all [incidence, Sym2.mem_iff]

/-- **Even degree of a sum of triangle boundaries.** If a graph's edge chain is the sum of the
boundaries of triangles with three distinct vertices, every vertex has even degree. -/
public theorem even_degree_of_triangle_boundary {V T : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] [Fintype G.edgeSet] (S : Finset T) (a b c : T → V)
    (hnd : ∀ t ∈ S, a t ≠ b t ∧ b t ≠ c t ∧ c t ≠ a t)
    (hbd : ∑ t ∈ S, triangleBoundary (a t) (b t) (c t) = ∑ e ∈ G.edgeFinset, Finsupp.single e 1)
    (v : V) : Even (G.degree v) := by
  classical
  let count : (Sym2 V →₀ ZMod 2) →+ ZMod 2 :=
    Finsupp.liftAddHom fun e => AddMonoidHom.mulRight (incidence v e)
  have basis (e : Sym2 V) : count (Finsupp.single e 1) = incidence v e := by simp [count]
  have h := congrArg count hbd
  simp only [map_sum, triangleBoundary, map_add, basis] at h
  have hz := Finset.sum_eq_zero (s := S) fun t ht =>
    triangle_incidence v (hnd t ht).1 (hnd t ht).2.1 (hnd t ht).2.2
  rw [hz] at h
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [← G.card_incidenceFinset_eq_degree, G.incidenceFinset_eq_filter, ← Finset.sum_boole]
  exact h.symm

end PlanarQueueNumber
