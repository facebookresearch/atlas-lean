/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.CutParity

/-! # Algebra of finite even edge sets and triangular face cuts -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph

/-- **Even degrees.** Each neighbor set has even natural cardinality. On finite graphs this is
precisely the condition that all degrees are even. -/
@[expose] public def EvenDegrees {V : Type*} (K : SimpleGraph V) : Prop :=
  ∀ v, Even (Nat.card (K.neighborSet v))

/-- **Symmetric difference of even graphs.** A symmetric difference of two finite even graphs is
even. -/
public theorem even_symmetricDifference {V : Type*} [Finite V] {H K : SimpleGraph V}
    (hH : EvenDegrees H) (hK : EvenDegrees K) : EvenDegrees (symmDiff H K) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  intro v
  have parity (G : SimpleGraph V) : (Nat.card (G.neighborSet v) : ZMod 2) =
      ∑ w : V, (if G.Adj v w then (1 : ZMod 2) else 0) := by
    rw [Finset.sum_boole, Nat.card_eq_fintype_card, card_neighborSet_eq_degree,
      ← card_neighborFinset_eq_degree]
    congr 2
    ext w
    simp
  have zero (G : SimpleGraph V) (h : EvenDegrees G) :
      ∑ w : V, (if G.Adj v w then (1 : ZMod 2) else 0) = 0 :=
    (parity G).symm.trans (ZMod.natCast_eq_zero_iff_even.mpr (h v))
  have coeff (w : V) : (if (symmDiff H K).Adj v w then (1 : ZMod 2) else 0) =
      (if H.Adj v w then 1 else 0) + (if K.Adj v w then 1 else 0) := by
    by_cases ha : H.Adj v w <;> by_cases hb : K.Adj v w <;>
      simp [symmDiff_def,sup_adj,sdiff_adj,ha,hb,show (1:ZMod 2)+1=0 by decide]
  apply ZMod.natCast_eq_zero_iff_even.mp
  rw [parity]; simp_rw [coeff]; rw [Finset.sum_add_distrib,zero H hH,zero K hK,zero_add]

/-- **Additivity of the face cut.** Removing or adding faces by symmetric difference removes or
adds their boundaries modulo two. -/
public theorem edgeCut_symmDiff {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (S T : Set (Option (Cell G f))) : edgeCut (symmDiff S T) = symmDiff (edgeCut S) (edgeCut T) :=
      by
  classical
  ext a b
  simp only [symmDiff_def,sup_adj,sdiff_adj,edgeCut,Set.mem_union,Set.mem_sdiff]
  tauto

/-- **Cut of a single triangle.** Cutting out one empty face gives precisely the three edges on
its three vertices. -/
public theorem edgeCut_singleton_adj {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hs : Separated G f) (hgp : GeneralPosition f) {t : Cell G f} {u v : V} :
    (edgeCut {some t}).Adj u v ↔ u ≠ v ∧ u ∈ t.val ∧ v ∈ t.val := by
  constructor
  · rintro ⟨huv,he⟩
    refine ⟨huv.ne,(cell_incident_iff hs hgp huv.ne).mpr ?_⟩
    change ¬ (leftOf G f u v = some t ↔ leftOf G f v u = some t) at he
    tauto
  · rintro ⟨huv,hm⟩
    rcases (cell_incident_iff hs hgp huv).mp hm with hl | hr
    · obtain ⟨_,hf,_⟩ := triangle_of_leftOf_some hl
      exact ⟨hf.2.1,fun hh => not_opposite_self hl (hh.mp hl)⟩
    · obtain ⟨_,hf,_⟩ := triangle_of_leftOf_some hr
      exact ⟨hf.2.1.symm,fun hh => not_opposite_self (hh.mpr hr) hr⟩

/-- **Parity of a face cut.** A face cut omitting the exterior is an even subgraph of the drawn
graph. -/
public theorem even_faceCut {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {S : Set (Option (Cell G f))}
    (hS : none ∉ S) : EvenDegrees (edgeCut S) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  intro v
  rw [Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
  exact edgeCut_even hs hgp S hS v

/-- **Uniqueness from the edge boundary.** If two sets of actual faces excluding the exterior have
the same primal edge graph as boundary, they coincide. -/
public theorem edgeCut_injective {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {S T : Set (Option (Cell G f))}
    (hS : none ∉ S) (hT : none ∉ T) (he : edgeCut S = edgeCut T) : S = T := by
  apply geometric_boundary_injective hs hgp hS hT
  ext d
  have eqv (A : Set (Option (Cell G f))) : d ∈ Dual.boundary (dartLeft f) (dartRight f) A ↔
      (edgeCut A).Adj d.fst d.snd := ⟨fun h => ⟨d.adj,h⟩,fun h => h.2⟩
  rw [eqv,eqv,he]

end PlanarQueueNumber.Geometry.Faces
