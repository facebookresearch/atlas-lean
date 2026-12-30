/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.VertexStar

/-! # The exterior root and connectivity of an enclosed triangulation -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph Relation

private theorem reachable_cell {V : Type*} [DecidableEq V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {u v r : V} {t : Cell G f} (ht : leftOf G f u v = some t) (hr : G.Reachable r u) :
    ∀ z ∈ t.val, G.Reachable r z := by
  obtain ⟨c,h,rfl⟩ := triangle_of_leftOf_some ht
  intro z hz
  simp only [cellOf,Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl
  · exact hr
  · exact hr.trans h.2.1.reachable
  · exact hr.trans h.2.2.2.1.symm.reachable

/-- **Exterior incidence at the outer triangle.** For an enclosing counterclockwise triangle the
right face at a cyclic boundary edge is the exterior node of the augmented dual. -/
public theorem right_outer_none {V : Type*} [Finite V] [DecidableEq V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {G : SimpleGraph (V ⊕ Fin 3)} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H
      f) G)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    (i : Fin 3) (he : G.Adj (.inr i) (.inr (i + 1))) : leftOf G f (.inr (i + 1)) (.inr i) = none :=
      by
  let finiteV : Fintype V := Fintype.ofFinite V
  cases hh : leftOf G f (.inr (i+1)) (.inr i) with
  | none => rfl
  | some t =>
    obtain ⟨d,h,_⟩ := triangle_of_leftOf_some hh
    exact ((outer_edge_faces hgp hm ho hin i he).2 ⟨d,emptyTri_iff_leftCandidate.mp h⟩).elim

/-- **The outer root is not interior.** The vertex at corner zero of the enclosing triangle
belongs to the boundary of every bounded face region that contains the corner. -/
public theorem enclosing_root_boundary {V : Type*} [Finite V] [DecidableEq V]
    {f : V ⊕ Fin 3 → ℝ × ℝ}
    {G : SimpleGraph (V ⊕ Fin 3)} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H
      f) G)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    (he : G.Adj (.inr 0) (.inr 1)) {A : Set (Option (Cell G f))} (ha : none ∉ A) :
    Sum.inr 0 ∈ (regionGraph A).support → Sum.inr 0 ∈ (edgeCut A).support := by
  let finiteV : Fintype V := Fintype.ofFinite V
  exact root_exclusion hgp hm ha he (Or.inr (right_outer_none hgp hm ho hin 0 he))

/-- **Connectivity inside the enclosing triangle.** A finite maximal general-position drawing
containing a triangle strictly enclosing all other vertices has connected underlying graph. -/
public theorem connected_enclosed {V : Type*} [Finite V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {G : SimpleGraph (V ⊕ Fin 3)} (hgp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H
      f) G)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    (outer : ∀ i j : Fin 3, i ≠ j → G.Adj (.inr i) (.inr j)) : G.Connected := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have hs := separated_of_free hgp.1 hm.prop
  let r : V ⊕ Fin 3 := Sum.inr 0
  have corner (j : Fin 3) : G.Reachable r (.inr j) := by
    by_cases h : (0 : Fin 3) = j
    · subst j; exact .rfl
    · exact (outer _ _ h).reachable
  let R : Option (Cell G f) → Prop := Option.elim' True (fun t => ∀ v ∈ t.val, G.Reachable r v)
  have pass {u v : V ⊕ Fin 3} (h : G.Adj u v) : R (leftOf G f u v) → R (leftOf G f v u) := by
    cases hr : leftOf G f v u with
    | none => exact fun _ => True.intro
    | some t =>
      cases hl : leftOf G f u v with
      | some t' =>
        intro hR
        have hv := ((cell_incident_iff hs hgp h.ne).mpr (Or.inl hl)).2
        exact reachable_cell hr (hR v hv)
      | none =>
        intro _
        apply reachable_cell hr
        have no (hex : ∃ z, u = .inl z ∨ v = .inl z) : False := by
          obtain ⟨c,hc,_⟩ := (interior_edge_faces hgp hm hin h hex).1
          have hh := leftOf_eq_some hs hgp (emptyTri_iff_leftCandidate.mpr hc)
          rw [hl] at hh; contradiction
        cases v with
        | inl z => exact (no ⟨z,Or.inr rfl⟩).elim
        | inr j => exact corner j
  have faces (t : Option (Cell G f)) : R t := by
    induction dual_connected hs hgp t with
    | refl => trivial
    | tail _ st ih =>
      obtain ⟨d,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := st
      · exact pass d.adj ih
      · exact pass d.adj.symm ih
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨r,?_⟩
  rintro (v | j)
  · let c (i : Fin 3) := f (.inr i)
    have hoc : 0 < Orient c 0 1 2 := by rwa [orient_eq]
    have hull : f (.inl v) ∈ convexHull ℝ {c 0,c 1,c 2} := by
      apply (triangle_mem_iff_edge_signs (c 0) (c 1) (c 2) (f (.inl v)) hoc).1.mpr
      change 0 ≤ Orient f (.inr 0) (.inr 1) (.inl v) ∧ 0 ≤ Orient f (.inr 1) (.inr 2) (.inl v) ∧
        0 ≤ Orient f (.inr 2) (.inr 0) (.inl v)
      simp only [orient_eq]
      exact ⟨(hin v 0).le,(hin v 1).le,(hin v 2).le⟩
    obtain ⟨a,b,c',hf,hv⟩ := face_cover_triangle hgp hm (outer 0 1 (by decide)) (outer 1 2
      (by decide))
      (outer 2 0 (by decide)) ho hull
    have hv' : Sum.inl v = a ∨ Sum.inl v = b ∨ Sum.inl v = c' := by
      by_contra! hnone
      exact hf.not_mem_closed_of_ne hgp hnone.1 hnone.2.1 hnone.2.2 hv
    apply faces (some (cellOf hf)) (.inl v)
    simpa [cellOf] using hv'
  · exact corner j

end PlanarQueueNumber.Geometry.Faces
