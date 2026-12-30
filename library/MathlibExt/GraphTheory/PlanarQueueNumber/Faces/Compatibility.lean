/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions adapted from the following files in this repository:
`library/CSLibExt/Complexity/NPComplete/FlipDistancePointSetTriangulation/Internal/Geometry.lean`
Copyright (c) Meta Platforms, Inc. and affiliates. Licensed under the repository LICENSE.
-/

module

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.Coordinates
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # Fixed-placement maximality and proper crossings -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **Compatibility of drawn edges.** Distinct unordered graph edges intersect only at common ends
in this placement. -/
public def EdgeCompatible {V : Type*} (pts : V → ℝ × ℝ) (G : SimpleGraph V) : Prop :=
  ∀ ⦃a b c d⦄, G.Adj a b → G.Adj c d → s(a, b) ≠ s(c, d) →
    SimpleGraph.Segment (pts a) (pts b) ∩ SimpleGraph.Segment (pts c) (pts d) ⊆
      ({pts a, pts b} : Set (ℝ × ℝ)) ∩ {pts c, pts d}

/-- **Equivalent descriptions of crossing-free drawings.** Labeling edges by unordered pairs or by
their two-element vertex sets gives the same crossing-free condition. -/
public theorem edgeCompatible_iff {V : Type*} {pts : V → ℝ × ℝ} {G : SimpleGraph V} :
    EdgeCompatible pts G ↔ CrossingFree G pts := by
  have eqv (a b c d : V) : s(a, b) = s(c, d) ↔ ({a, b} : Set V) = {c, d} := by
    rw [Sym2.eq_iff, Set.pair_eq_pair_iff]
  constructor <;> intro h a b c d hab hcd hne
  · exact h hab hcd (hne ∘ (eqv a b c d).mp)
  · exact h hab hcd (hne ∘ (eqv a b c d).mpr)

private theorem orient_affine {a b c d p : ℝ × ℝ} {s t : ℝ} (hst : s + t = 1)
    (h : s • c + t • d = p) : orient a b p = s * orient a b c + t * orient a b d := by
  have hs : s = 1 - t := by linarith
  rw [← h, hs]
  simp only [orient, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

private theorem line_zero {a b p : ℝ × ℝ} (hp : p ∈ segment ℝ a b) : orient a b p = 0 := by
  obtain ⟨s, t, _, _, hst, h⟩ := hp
  rw [orient_affine hst h]
  unfold orient
  ring

-- Under general position, a third vertex never belongs to the segment of a pair of other
-- vertices.
public theorem not_mem_segment_of_ne {V : Type*} {pts : V → ℝ × ℝ} (hgp : GeneralPosition pts)
    {u v w : V} (hwu : w ≠ u) (hwv : w ≠ v) : pts w ∉ segment ℝ (pts u) (pts v) := by
  intro h
  by_cases huv : u = v
  · subst v
    exact hwu (hgp.1 (by simpa using h))
  · exact hgp.2 u v w huv hwu.symm hwv.symm (line_zero h)

-- Two segments from a common endpoint to distinct other labels in general position meet only at
-- the common endpoint.
public theorem segment_inter_shared_endpoint {V : Type*} {pts : V → ℝ × ℝ} (hgp : GeneralPosition
    pts)
    {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    segment ℝ (pts u) (pts v) ∩ segment ℝ (pts u) (pts w) ⊆ {pts u} := by
  rw [← segment_eq_segment, ← segment_eq_segment]
  exact fun _ hp => eq_start_of_mem_two_sides (hgp.2 u v w huv huw hvw) hp.1 hp.2

private theorem signs_of_meeting {a b c d p : ℝ × ℝ}
    (hp : p ∈ segment ℝ a b) (hq : p ∈ segment ℝ c d)
    (hc : orient a b c ≠ 0) (hd : orient a b d ≠ 0) : Straddles (orient a b c) (orient a b d) := by
  obtain ⟨s, t, hs, ht, hst, h⟩ := hq
  have he := (orient_affine (a := a) (b := b) hst h).symm.trans (line_zero hp)
  have pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : 0 < s*x + t*y := by
    by_cases hzero : s = 0
    · have htone : t = 1 := by linarith
      simpa [hzero, htone] using hy
    · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne hs (Ne.symm hzero)) hx)
        (mul_nonneg ht hy.le)
  rcases lt_or_gt_of_ne hc with hc | hc <;> rcases lt_or_gt_of_ne hd with hd | hd
  · have hneg := pos _ _ (neg_pos.mpr hc) (neg_pos.mpr hd)
    linarith
  · exact Or.inr ⟨hc, hd⟩
  · exact Or.inl ⟨hc, hd⟩
  · exact ((pos _ _ hc hd).ne' he).elim

/-- **Proper crossing of nonincident segments.** Segments with disjoint endpoint labels in a
general-position placement meet exactly at proper crossings. -/
public theorem segment_inter_nonempty_iff_crosses {V : Type*} {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {u v x y : V} (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x)
      (hvy : v ≠ y) :
    (segment ℝ (pts u) (pts v) ∩ segment ℝ (pts x) (pts y)).Nonempty ↔ Crosses pts u v x y := by
  constructor
  · rintro ⟨p, hp, hq⟩
    by_cases huv : u = v
    · subst v
      have he : p = pts u := by simpa using hp
      exact (not_mem_segment_of_ne hgp hux huy (he ▸ hq)).elim
    by_cases hxy : x = y
    · subst y
      have he : p = pts x := by simpa using hq
      exact (not_mem_segment_of_ne hgp hux.symm hvx.symm (he ▸ hp)).elim
    simp only [Crosses, orient_eq]
    exact ⟨signs_of_meeting hq hp (hgp.2 _ _ _ hxy hux.symm huy.symm)
      (hgp.2 _ _ _ hxy hvx.symm hvy.symm),
      signs_of_meeting hp hq (hgp.2 _ _ _ huv hux hvx) (hgp.2 _ _ _ huv huy hvy)⟩
  · intro h
    obtain ⟨hs, hsl, ht, htl, he⟩ := crossParam_spec h.1 h.2
    refine ⟨_, ⟨_, _, (sub_nonneg.mpr hsl.le), hs.le, sub_add_cancel .., rfl⟩,
      _, _, sub_nonneg.mpr htl.le, ht.le, sub_add_cancel .., he.symm⟩

private theorem segmentsMeetAtEndpoints_iff_not_crosses
    {V : Type*} {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V} :
    EdgeCompatible pts T ↔
      ∀ u v x y, T.Adj u v → T.Adj x y → ¬ Crosses pts u v x y := by
  constructor
  · intro h u v x y huv hxy hcr
    have ⟨_, _, hux, huy, hvx, hvy⟩ := hcr.distinct
    have hne : s(u, v) ≠ s(x, y) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hux rfl
      · exact huy rfl
    obtain ⟨z, hz1, hz2⟩ :=
      (segment_inter_nonempty_iff_crosses hgp hux huy hvx hvy).mpr hcr
    have hsub := h huv hxy hne
    rw [segment_eq_segment, segment_eq_segment] at hsub
    have hzmem := hsub ⟨hz1, hz2⟩
    rcases hzmem.1 with rfl | rfl <;> rcases hzmem.2 with h' | h'
    · exact hux (hgp.1 h')
    · exact huy (hgp.1 h')
    · exact hvx (hgp.1 h')
    · exact hvy (hgp.1 h')
  · intro h u v x y huv hxy hne
    rw [segment_eq_segment, segment_eq_segment]
    have huv' : u ≠ v := T.ne_of_adj huv
    have hxy' : x ≠ y := T.ne_of_adj hxy
    by_cases hux : u = x
    · subst hux
      have hvy : v ≠ y := fun hvy => hne (by subst hvy; rfl)
      exact (segment_inter_shared_endpoint hgp huv' hxy' hvy).trans (by simp)
    by_cases huy : u = y
    · subst huy
      have hvx : v ≠ x := fun hvx => hne (by subst hvx; exact Sym2.eq_swap)
      rw [segment_symm ℝ (pts x) (pts u)]
      exact (segment_inter_shared_endpoint hgp huv' hxy'.symm hvx).trans (by simp)
    by_cases hvx : v = x
    · subst hvx
      rw [segment_symm ℝ (pts u) (pts v)]
      exact (segment_inter_shared_endpoint hgp huv'.symm hxy' huy).trans (by simp)
    by_cases hvy : v = y
    · subst hvy
      rw [segment_symm ℝ (pts u) (pts v), segment_symm ℝ (pts x) (pts v)]
      exact (segment_inter_shared_endpoint hgp huv'.symm hxy'.symm hux).trans (by simp)
    intro z hz
    exfalso
    exact h u v x y huv hxy
      ((segment_inter_nonempty_iff_crosses hgp hux huy hvx hvy).mp ⟨z, hz⟩)

-- Characterization of `IsTriangulation` in general position: crossing-free and maximal.
/-- **Maximality by obstruction.** For a general-position placement, a graph is maximal
crossing-free exactly when its edges do not cross and every missing edge crosses an existing edge.
-/
public theorem isTriangulation_iff {V : Type*} {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V} :
    Maximal (EdgeCompatible pts) T ↔
      (∀ u v x y, T.Adj u v → T.Adj x y → ¬ Crosses pts u v x y) ∧
      (∀ u v, u ≠ v → ¬ T.Adj u v →
        ∃ x y, T.Adj x y ∧ Crosses pts u v x y) := by
  constructor
  · intro hT
    have hnc := (segmentsMeetAtEndpoints_iff_not_crosses (T := T) hgp).mp hT.prop
    refine ⟨hnc, fun u v huv hna => ?_⟩
    by_contra hnone
    push Not at hnone
    let T' : SimpleGraph V :=
      { Adj := fun a b => T.Adj a b ∨ (a = u ∧ b = v) ∨ (a = v ∧ b = u)
        symm := ⟨by
          rintro a b (h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact Or.inl h.symm
          · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
        loopless := ⟨fun a h => by
          rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
          · exact T.ne_of_adj h rfl
          · exact huv h
          · exact huv h.symm⟩ }
    have hle : T ≤ T' := fun _ _ h => Or.inl h
    have hT'nc : EdgeCompatible pts T' := by
      rw [segmentsMeetAtEndpoints_iff_not_crosses hgp]
      intro a b c d hab hcd hcr
      rcases hab with hab | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnc a b c d hab hcd hcr
        · exact hnone a b hab hcr.symm
        · exact hnone a b hab hcr.symm.swap_left
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnone c d hcd hcr
        · exact hcr.distinct.2.2.1 rfl
        · exact hcr.distinct.2.2.2.1 rfl
      · rcases hcd with hcd | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hnone c d hcd hcr.swap_left
        · exact hcr.distinct.2.2.2.1 rfl
        · exact hcr.distinct.2.2.1 rfl
    have hge : T' ≤ T := hT.le_of_ge hT'nc hle
    exact hna (hge (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  · rintro ⟨hnc, hmax⟩
    refine ⟨(segmentsMeetAtEndpoints_iff_not_crosses (T := T) hgp).mpr hnc,
      fun T' hT' hle u v huv => ?_⟩
    by_contra hna
    have hT'nc := (segmentsMeetAtEndpoints_iff_not_crosses (T := T') hgp).mp hT'
    obtain ⟨x, y, hxy, hcr⟩ := hmax u v (T'.ne_of_adj huv) hna
    exact hT'nc u v x y huv (hle hxy) hcr

end PlanarQueueNumber.Geometry.Faces
