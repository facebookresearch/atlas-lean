/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.FaceExistence
public import MathlibExt.GraphTheory.PlanarQueueNumber.MaximalDrawing

/-! # Incidences of edges with empty triangles of an enclosed maximal drawing -/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph

/-- **Two descriptions of an empty triangle.** The determinant half-plane description of an empty
left triangle agrees with the positive-orientation, open-hull description. -/
public theorem emptyTri_iff_leftCandidate {V : Type*} {G : SimpleGraph V} {f : V → ℝ × ℝ}
    {a b c : V} : EmptyTri f G a b c ↔ LeftCandidate G f a b c := by
  have eqv (ho : 0 < Orient f a b c) (z : V) :
      f z ∈ interior (convexHull ℝ {f a, f b, f c}) ↔
      0 < orient (f a) (f b) (f z) ∧ 0 < orient (f b) (f c) (f z) ∧
        0 < orient (f c) (f a) (f z) := by
    simp only [← orient_eq f]
    exact (triangle_mem_iff_edge_signs _ _ _ _ ho).2
  constructor
  · rintro ⟨ho, hab, hbc, hca, he⟩
    exact ⟨hab, hbc, hca, (orient_eq f a b c) ▸ ho, fun z hz => he z ((eqv ho z).mpr hz)⟩
  · rintro ⟨hab, hbc, hca, ho, he⟩
    rw [← orient_eq f a b c] at ho
    exact ⟨ho, hab, hbc, hca, fun z hz => he z ((eqv ho z).mp hz)⟩

/-- **Left face of a directed edge.** An edge of a maximal general-position drawing has exactly
one empty left triangle if any vertex lies strictly to the left of the edge. -/
public theorem existsUnique_left {V : Type*} [Finite V] {G : SimpleGraph V} {f : V → ℝ × ℝ}
    (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K f) G) {a b : V}
    (hab : G.Adj a b) (hpop : ∃ v, 0 < orient (f a) (f b) (f v)) : ∃! c, LeftCandidate G f a b c :=
      by
  let finiteV : Fintype V := Fintype.ofFinite V
  have ep : EdgeCompatible f = (fun K => CrossingFree K f) := funext
    fun _ => propext edgeCompatible_iff
  obtain ⟨c, hc⟩ := exists_emptyTri_left hgp (ep.symm ▸ hm) hab (by simpa only [orient_eq] using
    hpop)
  refine ⟨c, emptyTri_iff_leftCandidate.mp hc, ?_⟩
  exact fun d hd => leftCandidate_unique (separated_of_free hgp.1 hm.prop) hgp.2 hd
    (emptyTri_iff_leftCandidate.mp hc)

private theorem weighted_orient (u v a b c p : ℝ × ℝ) :
    orient b c p * orient u v a + orient c a p * orient u v b + orient a b p * orient u v c =
      orient a b c * orient u v p := by unfold orient; ring

private theorem pos_of_zero_sum {r s t x y z : ℝ} (hr : 0 < r) (hs : 0 < s) (ht : 0 < t)
    (h : r * x + s * y + t * z = 0) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) : 0 < x ∨ 0 < y ∨ 0 < z := by
  by_contra! hall
  obtain ⟨hx, hy, hz⟩ := hall
  have hx' := mul_nonpos_of_nonneg_of_nonpos hr.le hx
  have hy' := mul_nonpos_of_nonneg_of_nonpos hs.le hy
  have hz' := mul_nonpos_of_nonneg_of_nonpos ht.le hz
  rcases hn with h₁ | h₂ | h₃
  · linarith [mul_neg_of_pos_of_neg hr (lt_of_le_of_ne hx h₁)]
  · linarith [mul_neg_of_pos_of_neg hs (lt_of_le_of_ne hy h₂)]
  · linarith [mul_neg_of_pos_of_neg ht (lt_of_le_of_ne hz h₃)]

private theorem populated_at_interior {V : Type*} {f : V ⊕ Fin 3 → ℝ × ℝ}
    (hgp : GeneralPosition f) (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v)))
    {a b : V ⊕ Fin 3} (hab : a ≠ b) (hinner : ∃ v, a = .inl v ∨ b = .inl v) :
    ∃ z, 0 < orient (f a) (f b) (f z) := by
  obtain ⟨v, hv⟩ := hinner
  let c (i : Fin 3) := f (.inr i)
  let d (i : Fin 3) := orient (f a) (f b) (c i)
  have hh : orient (f a) (f b) (f (.inl v)) = 0 := by
    rcases hv with rfl | rfl <;> unfold orient <;> ring
  have hs := weighted_orient (f a) (f b) (c 0) (c 1) (c 2) (f (.inl v))
  rw [hh, mul_zero] at hs
  have hn : d 0 ≠ 0 ∨ d 1 ≠ 0 ∨ d 2 ≠ 0 := by
    have ne (i : Fin 3) (ha : a ≠ .inr i) (hb : b ≠ .inr i) : d i ≠ 0 := hgp.2 _ _ _ hab ha hb
    by_contra! hn
    have eqv (i : Fin 3) (hz : d i = 0) : a = .inr i ∨ b = .inr i := by
      by_contra! h
      exact ne i h.1 h.2 hz
    have h₀ := eqv 0 hn.1
    have h₁ := eqv 1 hn.2.1
    have h₂ := eqv 2 hn.2.2
    have distinct : ∀ i j : Fin 3, i ≠ j → (Sum.inr i : V ⊕ Fin 3) ≠ .inr j :=
      fun _ _ h he => h (Sum.inr.inj he)
    grind
  obtain h | h | h := pos_of_zero_sum (hin v 1) (hin v 2) (hin v 0) hs hn
  · exact ⟨.inr 0, h⟩
  · exact ⟨.inr 1, h⟩
  · exact ⟨.inr 2, h⟩

/-- **Two faces at an interior edge.** Every edge with an original (strictly interior) endpoint in
an enclosed maximal general-position drawing has exactly one empty triangle on each side. -/
public theorem interior_edge_faces {V : Type*} [Finite V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {H : SimpleGraph (V ⊕ Fin 3)} (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K
      f) H)
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v))) {a b : V ⊕ Fin 3} (hab : H.Adj a b)
    (hinner : ∃ v, a = .inl v ∨ b = .inl v) :
    (∃! c, LeftCandidate H f a b c) ∧ (∃! d, LeftCandidate H f b a d) := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨v, hv⟩ := hinner
  exact ⟨existsUnique_left hgp hm hab (populated_at_interior hgp hin hab.ne ⟨v, hv⟩),
    existsUnique_left hgp hm hab.symm (populated_at_interior hgp hin hab.ne.symm ⟨v, hv.symm⟩)⟩

/-- **Face incidence on the outer triangle.** Every counterclockwise side of the enclosing
triangle has exactly one empty triangle on its left and none on its right. -/
public theorem outer_edge_faces {V : Type*} [Finite V] {f : V ⊕ Fin 3 → ℝ × ℝ}
    {H : SimpleGraph (V ⊕ Fin 3)} (hgp : GeneralPosition f) (hm : Maximal (fun K => CrossingFree K
      f) H)
    (ho : 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)))
    (hin : ∀ v, Inside (f ∘ Sum.inr) (f (.inl v))) (i : Fin 3)
    (he : H.Adj (.inr i) (.inr (i + 1))) :
    (∃! c, LeftCandidate H f (.inr i) (.inr (i + 1)) c) ∧
    ¬ ∃ c, LeftCandidate H f (.inr (i + 1)) (.inr i) c := by
  let finiteV : Fintype V := Fintype.ofFinite V
  let c (j : Fin 3) := f (.inr j)
  have hc (j : Fin 3) : 0 < orient (c j) (c (j+1)) (c (j+2)) := by
    fin_cases j
    · exact ho
    · change 0 < orient (c 1) (c 2) (c 0)
      rwa [Geometry.orient_cyclic (c 0)]
    · change 0 < orient (c 2) (c 0) (c 1)
      rwa [Geometry.orient_cyclic (c 1), Geometry.orient_cyclic (c 0)]
  refine ⟨existsUnique_left hgp hm he ⟨.inr (i+2), hc i⟩, ?_⟩
  rintro ⟨v, _, _, _, hv, _⟩
  have hneg : orient (c i) (c (i+1)) (f v) < 0 := by
    change 0 < orient (c (i+1)) (c i) (f v) at hv
    rw [Geometry.orient_swap (c (i+1)) (f v), Geometry.orient_cyclic (c i), neg_pos] at hv
    exact hv
  rcases v with v | j
  · exact (hin v i).not_gt hneg
  · have next : ∀ i j : Fin 3, j = i ∨ j = i+1 ∨ j = i+2 := by decide
    rcases next i j with rfl | rfl | rfl
    · simp [c, orient] at hneg
    · change orient (c i) (c (i+1)) (c (i+1)) < 0 at hneg
      unfold orient at hneg
      linarith
    · exact (hc i).not_gt hneg

end PlanarQueueNumber.Geometry.Faces
