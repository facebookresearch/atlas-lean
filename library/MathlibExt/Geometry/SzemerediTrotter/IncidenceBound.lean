/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SzemerediTrotter.CrossingLemma
public import MathlibExt.Geometry.SzemerediTrotter.PlaneIncidenceDrawing
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.ReduceModChar
import Mathlib.Topology.Sheaves.Presheaf
import MathlibExt.Geometry.SzemerediTrotter.PlanarSweep

/-!
# The Szemerédi–Trotter incidence bound

A straight-line drawing has at most three times as many edges as vertices in every crossing-free
subdrawing (`PlanarSweep.straightLine_edge_bound`, from the sweep), so the incidence drawing has
at least `|E| ^ 3 / (64 * |P| ^ 2)` crossings once it has `|E| ≥ 4 * |P|` edges. With the upper
bound of `|L| ^ 2` crossings and the bound `|I| ≤ |E| + |L|` on incidences this gives
`IncidenceAlgebra.szemerediTrotter_plane`: for finite sets of points and lines in the Euclidean
plane, the number of incidences is at most
`C * (|P| ^ (2 / 3) * |L| ^ (2 / 3) + |P| + |L|)` for an absolute constant `C`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

noncomputable section

open Set Function

namespace PlanarSweep

/-- Let `D` be a drawing of `G` in which every edge is the straight segment between its endpoints
(`hstraight`). If `E` is a set of edges of `G` (`hsub`) whose endpoints all lie in `t` (`hends`) and
no crossing of `D` has both of its edges in `E` (`hfree`), then `E` has at most `3 * |t|` elements.
This is the planar edge bound for straight-line drawings, proved by a sweep. -/
theorem straightLine_edge_bound {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (D : GraphDrawing G)
    (hstraight : ∀ u v : V, ∀ h : G.Adj u v,
      range (D.edgeArc h).toFun = segment ℝ (D.vertexMap u) (D.vertexMap v))
    (t : Finset V) (E : Finset (Sym2 V))
    (hsub : E ⊆ G.edgeFinset) (hends : ∀ e ∈ E, e.toFinset ⊆ t)
    (hfree : ∀ x ∈ D.crossings,
      CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) :
    E.card ≤ 3 * t.card := by
  classical
  obtain ⟨k, hk⟩ := exists_separating_shear D.vertexMap_injective
  let point (v : V) := shear k (D.vertexMap v)
  have hpointX : Injective (fun v => (point v).1) := hk
  have hpoint : Injective point := fun _ _ he => hpointX (congrArg Prod.fst he)
  have orient (e : ↥E) : ∃ u v : V, s(u, v) = e.val ∧ (point u).1 < (point v).1 := by
    let u := e.val.out.1
    let v := e.val.out.2
    have heq : s(u, v) = e.val := e.val.out_eq
    have huv : G.Adj u v :=
      SimpleGraph.mem_edgeFinset.mp (heq ▸ hsub e.property)
    rcases lt_or_gt_of_ne (fun h => huv.ne (hpointX h)) with h | h
    · exact ⟨u, v, heq, h⟩
    · exact ⟨v, u, Sym2.eq_swap.trans heq, h⟩
  choose left right orient using orient
  let edge (e : ↥E) : SweepEdge := ⟨point (left e), point (right e), (orient e).2⟩
  have hedge : Injective edge := by
    intro e f heq
    have hl := hpoint (congrArg SweepEdge.start heq)
    have hr := hpoint (congrArg SweepEdge.finish heq)
    apply Subtype.ext
    rw [← (orient e).1, ← (orient f).1, hl, hr]
  have hadj (e : ↥E) : G.Adj (left e) (right e) :=
    SimpleGraph.mem_edgeFinset.mp (by rw [(orient e).1]; exact hsub e.property :
      s(left e, right e) ∈ G.edgeFinset)
  have hend (e : ↥E) : left e ∈ t ∧ right e ∈ t := by
    have h := hends e e.property
    rw [← (orient e).1, Sym2.toFinset_mk_eq] at h
    exact ⟨h (Finset.mem_insert_self _ _),
      h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩
  have hrange (e : ↥E) : segment ℝ (edge e).start (edge e).finish =
      shear k '' range (D.edgeArc (hadj e)).toFun := by
    rw [hstraight]
    exact (image_segment ℝ (shear k).toAffineMap _ _).symm
  let S : SweepDrawing :=
    { vertices := t.image point
      edges := Finset.univ.image edge
      distinctAbscissae := by
        intro a ha b hb heq
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (show a ∈ t.image point from ha)
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp (show b ∈ t.image point from hb)
        exact congrArg point (hpointX heq)
      endpoints := by
        intro a ha
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        exact ⟨Finset.mem_image_of_mem point (hend e).1, Finset.mem_image_of_mem point (hend e).2⟩
      vertexOnEdge := by
        intro a ha v hv hm
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hv
        rw [hrange e] at hm
        obtain ⟨q, hq, hqeq⟩ := hm
        have hqw : q = D.vertexMap w := shear_injective k hqeq
        subst q
        by_contra! h
        exact D.no_vertex_on_edge _ _ _ (hadj e)
          (fun he => h.1 (congrArg point he)) (fun he => h.2 (congrArg point he)) hq
      vertexAtIntersection := by
        intro a ha b hb hne q hqa hqb
        obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp hb
        rw [hrange e] at hqa
        rw [hrange f] at hqb
        obtain ⟨p, hp, rfl⟩ := hqa
        obtain ⟨p', hp', hpEq⟩ := hqb
        obtain rfl := shear_injective k hpEq
        have he : s(left e, right e) ∈ E := by rw [(orient e).1]; exact e.property
        have hf : s(left f, right f) ∈ E := by rw [(orient f).1]; exact f.property
        have hne' : s(left e, right e) ≠ s(left f, right f) := by
          rw [(orient e).1, (orient f).1]
          exact fun heq => hne (congrArg edge (Subtype.ext heq))
        obtain ⟨w, hw, _, rfl⟩ :=
          CrossingDeletion.common_endpoint_of_intersection D hfree (hadj e) (hadj f) he hf hne'
            hp hp'
        apply Finset.mem_image_of_mem point
        apply hends _ he
        exact Sym2.mem_toFinset.mpr hw }
  have hE : S.edges.card = E.card := by
    change (Finset.univ.image edge).card = E.card
    rw [Finset.card_image_of_injective _ hedge, Finset.card_univ, Fintype.card_coe]
  have ht : S.vertices.card = t.card := Finset.card_image_of_injective _ hpoint
  rw [← hE, ← ht]
  exact S.card_edges_le_three_mul

end PlanarSweep


end

end

section

noncomputable section

namespace IncidenceAlgebra

open Set

attribute [local instance 2000] planeOrder planeLT planeLE planePartialOrder planePreorder

open scoped Classical in
/-- Suppose that for some `C > 0`, for all finite `P` and `L` (each line the affine span of two
points, `hline`) such that the incidence graph has at least `4 * |P|` edges, the incidence drawing
has at least `C * |E| ^ 3 / |P| ^ 2` crossings, where `E` is the edge set of the incidence graph.
Then the Szemerédi–Trotter bound holds, in the form of `szemerediTrotter_plane`. The proof combines
this with `|I| ≤ |E| + |L|` for the number `I` of incidences and with the upper bound `|L| ^ 2` on
the number of crossings (`planeIncidenceDrawing_numCrossings_le`). -/
theorem szemerediTrotter_of_incidence_crossing_inequality
    (hcross : ∃ C : ℝ, 0 < C ∧
      ∀ (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
        (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane)),
        4 * Fintype.card ↥P ≤ (planeIncidenceGraph P L).edgeFinset.card →
          C * ((planeIncidenceGraph P L).edgeFinset.card : ℝ) ^ 3 / (P.card : ℝ) ^ 2 ≤
            ((planeIncidenceDrawing P L hline).numCrossings : ℝ)) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  classical
  obtain ⟨C, hC, hcross⟩ := hcross
  let K : ℝ := max 4 (1 / C)
  have hK4 : 4 ≤ K := le_max_left _ _
  have hK1 : 1 ≤ K := by linarith
  have hK : 0 < K := by linarith
  have hCK : 1 ≤ C * K := by
    have h : 1 / C ≤ K := le_max_right _ _
    simpa only [mul_comm C K] using (div_le_iff₀ hC).mp h
  have hCK₃ : 1 ≤ C * K ^ (3 : ℕ) :=
    hCK.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hK1 (by decide)) hC.le)
  refine ⟨K, hK, ?_⟩
  intro P L hlines
  dsimp only
  by_cases hp : 0 < (P.card : ℝ)
  swap
  · have hP : P = ∅ := Finset.card_eq_zero.mp (by
      by_contra hn
      exact hp (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)))
    have hI : ((P.product L).filter fun x => x.1 ∈ x.2).card = 0 := by
      apply Finset.card_eq_zero.mpr
      apply Finset.eq_empty_of_forall_notMem
      intro z hz
      have hzP := (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1
      exact Finset.notMem_empty z.1 (hP ▸ hzP)
    rw [hI, Nat.cast_zero]
    positivity
  have hline (ℓ : AffineSubspace ℝ Plane) (hℓ : ℓ ∈ L) :
      ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane) := by
    obtain ⟨a, b, _, he⟩ := hlines ℓ hℓ
    exact ⟨a, b, he⟩
  let G := planeIncidenceGraph P L
  let e := G.edgeFinset.card
  let r := (P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ)
  have hi : ((P.product L).filter fun x => x.1 ∈ x.2).card ≤ e + L.card :=
    affine_incidence_card_le_edge_card_add P L hline
  have hr : 0 ≤ r := by
    exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have he : (e : ℝ) ≤ K * (r + (P.card : ℝ)) := by
    by_cases hlarge : 4 * Fintype.card ↥P ≤ e
    · have hUpper : ((planeIncidenceDrawing P L hline).numCrossings : ℝ) ≤
          (L.card : ℝ) ^ 2 := by
        exact_mod_cast planeIncidenceDrawing_numCrossings_le P L hline
      have hquot : C * (e : ℝ) ^ 3 / (P.card : ℝ) ^ 2 ≤ (L.card : ℝ) ^ 2 :=
        (hcross P L hline hlarge).trans hUpper
      have hcubic := (div_le_iff₀ (pow_pos hp 2)).mp hquot
      have hscaled : ((e : ℝ) / K) ^ (3 : ℕ) ≤ (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 := by
        rw [div_pow]
        apply (div_le_iff₀ (pow_pos hK 3)).mpr
        calc
          (e : ℝ) ^ 3 ≤ (C * K ^ 3) * (e : ℝ) ^ 3 := by
            simpa only [one_mul] using mul_le_mul_of_nonneg_right hCK₃
              (pow_nonneg (Nat.cast_nonneg e) 3)
          _ = C * (e : ℝ) ^ 3 * K ^ 3 := by ring
          _ ≤ ((L.card : ℝ) ^ 2 * (P.card : ℝ) ^ 2) * K ^ 3 :=
            mul_le_mul_of_nonneg_right hcubic (pow_nonneg hK.le 3)
          _ = (P.card : ℝ) ^ 2 * (L.card : ℝ) ^ 2 * K ^ 3 := by ring
      have hroot := edge_le_mul_rpow (div_nonneg (Nat.cast_nonneg e) hK.le)
        hp.le (Nat.cast_nonneg L.card) hscaled
      have heK : (e : ℝ) ≤ r * K := (div_le_iff₀ hK).mp hroot
      rw [mul_comm r K] at heK
      exact heK.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hp.le) hK.le)
    · simp only [Fintype.card_coe] at hlarge
      have hsmall : (e : ℝ) ≤ 4 * (P.card : ℝ) := by
        exact_mod_cast (Nat.le_of_lt (lt_of_not_ge hlarge))
      exact hsmall.trans ((mul_le_mul_of_nonneg_right hK4 hp.le).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hr) hK.le))
  have hi' : (((P.product L).filter fun x => x.1 ∈ x.2).card : ℝ) ≤ (e : ℝ) + L.card := by
    exact_mod_cast hi
  change (((P.product L).filter fun x => x.1 ∈ x.2).card : ℝ) ≤ K * (r + P.card + L.card)
  calc
    _ ≤ (e : ℝ) + L.card := hi'
    _ ≤ K * (r + P.card) + K * (L.card : ℝ) := by
      simpa only [one_mul] using add_le_add he
        (mul_le_mul_of_nonneg_right hK1 (Nat.cast_nonneg L.card))
    _ = _ := by ring

open scoped Classical in
/-- Suppose that for all finite `P` and `L` (each line the affine span of two points, `hline`),
every set `E` of edges of the incidence graph with all endpoints in `t` and no crossing of the
incidence drawing with both edges in `E` has at most `3 * |t|` elements (`hplanar`). Then the
Szemerédi–Trotter bound of `szemerediTrotter_plane` holds: `CrossingDeletion.cubic_bound` turns
`hplanar` into the crossing bound with `C = 1 / 64`, and
`szemerediTrotter_of_incidence_crossing_inequality` finishes. -/
theorem szemerediTrotter_of_planar_edge_bound
    (hplanar : ∀ (P : Finset Plane) (L : Finset (AffineSubspace ℝ Plane))
        (hline : ∀ ℓ ∈ L, ∃ a b : Plane, ℓ = affineSpan ℝ ({a, b} : Set Plane))
        (t : Finset ↥P) (E : Finset (Sym2 ↥P)),
      E ⊆ (planeIncidenceGraph P L).edgeFinset →
      (∀ e ∈ E, e.toFinset ⊆ t) →
      (∀ x ∈ (planeIncidenceDrawing P L hline).crossings,
        CrossingDeletion.firstEdge x ∉ E ∨ CrossingDeletion.secondEdge x ∉ E) →
      E.card ≤ 3 * t.card) :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  classical
  refine szemerediTrotter_of_incidence_crossing_inequality ⟨1 / 64, by norm_num, ?_⟩
  intro P L hline hdense
  have hc := CrossingDeletion.cubic_bound (planeIncidenceDrawing P L hline) (by
    rintro ⟨x, p, q, r, s⟩ hx
    simpa only [CrossingDeletion.firstEdge, CrossingDeletion.secondEdge, Sym2.toFinset_mk_eq]
      using planeIncidenceDrawing_crossing_disjoint hline hx) (hplanar P L hline) hdense
  rw [Fintype.card_coe] at hc
  refine le_trans (le_of_eq ?_) hc
  ring

/-- `planeCoordinates` maps the segment from `u` to `v` onto the segment between their
coordinates. -/
theorem planeCoordinates_image_segment (u v : Plane) :
    planeCoordinates '' segment ℝ u v =
      segment ℝ (planeCoordinates u) (planeCoordinates v) := by
  let f : Plane →ₗ[ℝ] ℝ × ℝ :=
    { toFun := planeCoordinates
      map_add' := fun x y => by simp [planeCoordinates]
      map_smul' := fun c x => by simp [planeCoordinates] }
  exact image_segment ℝ f.toAffineMap u v

open scoped Classical in
/-- The Szemerédi–Trotter incidence bound in the plane: there is a constant `C > 0` such that for
every finite set `P` of points and every finite set `L` of lines, each the affine span of two
distinct points, the number `I` of pairs `(p, ℓ)` with `p ∈ P`, `ℓ ∈ L` and `p ∈ ℓ` satisfies
`I ≤ C * (|P| ^ (2 / 3) * |L| ^ (2 / 3) + |P| + |L|)`. The proof draws the incidence graph by
straight segments (`planeIncidenceDrawing`) and applies the cubic crossing bound. -/
theorem szemerediTrotter_plane :
    ∃ C : ℝ, 0 < C ∧
      ∀ P : Finset Plane, ∀ L : Finset (AffineSubspace ℝ Plane),
        (∀ ℓ ∈ L, ∃ a b : Plane, a ≠ b ∧ ℓ = affineSpan ℝ ({a, b} : Set Plane)) →
        let I : ℕ := by
          classical
          exact ((P.product L).filter fun x => x.1 ∈ x.2).card
        (I : ℝ) ≤ C * ((P.card : ℝ) ^ (2 / 3 : ℝ) * (L.card : ℝ) ^ (2 / 3 : ℝ) +
          (P.card : ℝ) + (L.card : ℝ)) := by
  refine szemerediTrotter_of_planar_edge_bound ?_
  intro P L hline t E hsub hends hfree
  refine PlanarSweep.straightLine_edge_bound (planeIncidenceDrawing P L hline) ?_ t E hsub hends
    hfree
  intro u v h
  change range (planeEdgePath (u : Plane) (v : Plane)) =
    segment ℝ (planeCoordinates u) (planeCoordinates v)
  rw [planeEdgePath_range, planeCoordinates_image_segment]

end IncidenceAlgebra


end

end

end MathlibExt.Geometry.SzemerediTrotter
