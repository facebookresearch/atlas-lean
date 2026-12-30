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

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.FaceExistence

/-! # Disjoint interiors and empty closed faces in general position -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

-- The three labels of an empty face are pairwise distinct.
public theorem EmptyTri.distinct {V : Type*} {pts : V → ℝ × ℝ} {T : SimpleGraph V} {a b c : V}
    (h : EmptyTri pts T a b c) : a ≠ b ∧ b ≠ c ∧ a ≠ c :=
  ⟨T.ne_of_adj h.2.1, T.ne_of_adj h.2.2.1, (T.ne_of_adj h.2.2.2.1).symm⟩

-- Cyclically permuting a positively oriented empty face gives an empty face.
public theorem EmptyTri.cyclic {V : Type*} {pts : V → ℝ × ℝ} {T : SimpleGraph V} {a b c : V}
    (h : EmptyTri pts T a b c) : EmptyTri pts T b c a := by
  have hset : ({pts b, pts c, pts a} : Set (ℝ × ℝ)) = {pts a, pts b, pts c} := by
    ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  exact ⟨by rw [orient_cyclic]; exact h.1, h.2.2.1, h.2.2.2.1, h.2.1,
    by simpa [hset] using h.2.2.2.2⟩

/-- **Nonempty interior of a face.** The open triangle of an empty face contains its barycenter
and is nonempty. -/
public theorem EmptyTri.interior_nonempty {V : Type*} {pts : V → ℝ × ℝ} {T : SimpleGraph V}
    {a b c : V} (h : EmptyTri pts T a b c) :
    (interior (convexHull ℝ {pts a, pts b, pts c})).Nonempty := by
  let g := ((1 : ℝ) / 3) • pts a + ((1 : ℝ) / 3) • pts b + ((1 : ℝ) / 3) • pts c
  refine ⟨g, (mem_triangle_iff_bary h.1.ne').2.mpr ?_⟩
  have ⟨h1, h2, h3⟩ := bary_unique h.1.ne' (α := 1 / 3) (β := 1 / 3) (γ := 1 / 3) (by norm_num) rfl
  rw [← h1, ← h2, ← h3]
  norm_num

-- In general position the closed hull of an empty face contains no vertex other than its three
-- corners.
public theorem EmptyTri.not_mem_closed_of_ne {V : Type*} {pts : V → ℝ × ℝ} (hgp : GeneralPosition
    pts)
    {T : SimpleGraph V} {a b c w : V} (h : EmptyTri pts T a b c)
    (hwa : w ≠ a) (hwb : w ≠ b) (hwc : w ≠ c) :
    pts w ∉ convexHull ℝ {pts a, pts b, pts c} := by
  intro hw
  have ⟨hab, hbc, hac⟩ := h.distinct
  have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h.1.ne').1.mp hw
  have h1ne : bary1 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary1]
    exact div_ne_zero (orient_ne_zero hgp hbc hwc.symm hwb.symm) h.1.ne'
  have h2ne : bary2 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary2]
    exact div_ne_zero (orient_ne_zero hgp hac.symm hwa.symm hwc.symm) h.1.ne'
  have h3ne : bary3 (pts a) (pts b) (pts c) (pts w) ≠ 0 := by
    dsimp only [bary3]
    exact div_ne_zero (orient_ne_zero hgp hab hwb.symm hwa.symm) h.1.ne'
  exact h.2.2.2.2 w ((mem_triangle_iff_bary h.1.ne').2.mpr
    ⟨lt_of_le_of_ne h1 h1ne.symm, lt_of_le_of_ne h2 h2ne.symm, lt_of_le_of_ne h3 h3ne.symm⟩)

-- No edge of a crossing-free graph meets the interior of one of its empty triangles.
/-- **No edge through a face.** No drawn edge meets the open hull of an empty face of a
crossing-free general-position drawing. -/
public theorem EmptyTri.no_edge_meets_interior {V : Type*} {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hnc : EdgeCompatible pts T)
    {a b c u v : V} (h : EmptyTri pts T a b c) (huv : T.Adj u v) :
    segment ℝ (pts u) (pts v) ∩
      interior (convexHull ℝ {pts a, pts b, pts c}) =
      ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hzs, hzi⟩
  have hexit : ∀ w ∈ ({u, v} : Set (V)),
      w ∉ ({a, b, c} : Set (V)) →
        ∃ e1 e2 : V, T.Adj e1 e2 ∧ s(e1, e2) ≠ s(u, v) ∧
          (∃ q ∈ segment ℝ (pts u) (pts v) ∩ segment ℝ (pts e1) (pts e2),
            q ∉ ({pts u, pts v} : Set (ℝ × ℝ)) ∩ {pts e1, pts e2}) := by
    intro w hw hwnot
    obtain ⟨t, ht0, ht1, _, hzt, hzb⟩ := segment_exit_from_interior h.1.ne' hzi (h.2.2.2.2 w)
    set q := (1 - t) • z + t • pts w
    have hquv : q ∈ segment ℝ (pts u) (pts v) := by
      have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
      have hwu : pts w ∈ segment ℝ (pts u) (pts v) := by
        rcases hw with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact hconv hzs hwu (by linarith) ht0.le (by ring)
    have hme := mem_edge_of_bary_zero h.1.ne' hzt
    have hcase : ∃ e1 e2 : V, T.Adj e1 e2 ∧
        (e1 = a ∧ e2 = b ∨ e1 = b ∧ e2 = c ∨ e1 = c ∧ e2 = a) ∧
        q ∈ segment ℝ (pts e1) (pts e2) := by
      rcases hzb with hb1 | hb2 | hb3
      · exact ⟨b, c, h.2.2.1, Or.inr (Or.inl ⟨rfl, rfl⟩), hme.1 hb1⟩
      · exact ⟨c, a, h.2.2.2.1, Or.inr (Or.inr ⟨rfl, rfl⟩),
          segment_symm ℝ (pts a) (pts c) ▸ hme.2.1 hb2⟩
      · exact ⟨a, b, h.2.1, Or.inl ⟨rfl, rfl⟩, hme.2.2 hb3⟩
    obtain ⟨e1, e2, he12, hwhich, hqe⟩ := hcase
    have hne : s(e1, e2) ≠ s(u, v) := by
      intro heq
      have hwm : w ∈ s(u, v) := by rcases hw with rfl | rfl <;> simp
      rw [← heq] at hwm
      rcases Sym2.mem_iff.mp hwm with rfl | rfl <;>
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
    refine ⟨e1, e2, he12, hne, q, ⟨hquv, hqe⟩, ?_⟩
    rintro ⟨hquv_end, hqe_end⟩
    have hqw : q ≠ pts w := by
      intro hqeq
      rw [hqeq] at hqe_end
      rcases hqe_end with h' | h'
      · have heq := hgp.1 h'; subst heq
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
      · have heq := hgp.1 h'; subst heq
        rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hwnot
    have hq_other : ∀ w' : V, w' ∈ ({u, v} : Set (V)) → w' ≠ w → q ≠ pts w' := by
      intro w' hw' hww' hqeq
      have hzne : z ≠ pts w' := fun hzw' => h.2.2.2.2 w' (hzw' ▸ hzi)
      have hseg : segment ℝ (pts u) (pts v) = segment ℝ (pts w') (pts w) := by
        rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
        · exact (hww' rfl).elim
        · exact segment_symm ℝ _ _
        · rfl
        · exact (hww' rfl).elim
      rw [hseg] at hzs
      obtain ⟨α, β, hα, hβ, hαβ, hzcomb⟩ := hzs
      have hβ0 : β ≠ 0 := by
        rintro rfl
        have hα1 : α = 1 := by linarith
        subst hα1; apply hzne; simpa using hzcomb.symm
      have hcoeff : ((1 - t) * β + t) • (pts w - pts w') = 0 := by
        have hα' : α = 1 - β := by linarith
        have h1 : q - pts w' = ((1 - t) * β + t) • (pts w - pts w') := by
          change (1 - t) • z + t • pts w - pts w' = _
          rw [← hzcomb, hα']
          apply Prod.ext <;> simp <;> ring
        rw [← h1, hqeq, sub_self]
      have hpos : 0 < (1 - t) * β + t := by nlinarith
      have hzero : pts w - pts w' = 0 := (smul_eq_zero.mp hcoeff).resolve_left hpos.ne'
      exact hww'.symm (hgp.1 (sub_eq_zero.mp hzero))
    rcases hquv_end with h' | h'
    · by_cases hwu : u = w
      · exact hqw (hwu ▸ h')
      · exact hq_other u (by simp) hwu h'
    · by_cases hwv : v = w
      · exact hqw (hwv ▸ h')
      · exact hq_other v (by simp) hwv h'
  by_cases hu : u ∈ ({a, b, c} : Set (V))
  · by_cases hv : v ∈ ({a, b, c} : Set (V))
    · have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h.1.ne').2.mp hzi
      obtain ⟨α, β, hα, hβ, hαβ, hzcomb⟩ := hzs
      have hba := bary_left h.1.ne'
      have hbb := bary_mid h.1.ne'
      have hbc := bary_right h.1.ne'
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact T.ne_of_adj huv rfl
      · rw [← hzcomb, bary3_affine hαβ, hba.2.2, hbb.2.2] at h3; linarith
      · rw [← hzcomb, bary2_affine hαβ, hba.2.1, hbc.2.1] at h2; linarith
      · rw [← hzcomb, bary3_affine hαβ, hbb.2.2, hba.2.2] at h3; linarith
      · exact T.ne_of_adj huv rfl
      · rw [← hzcomb, bary1_affine hαβ, hbb.1, hbc.1] at h1; linarith
      · rw [← hzcomb, bary2_affine hαβ, hbc.2.1, hba.2.1] at h2; linarith
      · rw [← hzcomb, bary1_affine hαβ, hbc.1, hbb.1] at h1; linarith
      · exact T.ne_of_adj huv rfl
    · obtain ⟨e1, e2, he12, hne, q, hq, hqnot⟩ := hexit v (by simp) hv
      have hsub := hnc huv he12 hne.symm
      rw [segment_eq_segment, segment_eq_segment] at hsub
      exact hqnot (hsub hq)
  · obtain ⟨e1, e2, he12, hne, q, hq, hqnot⟩ := hexit u (by simp) hu
    have hsub := hnc huv he12 hne.symm
    rw [segment_eq_segment, segment_eq_segment] at hsub
    exact hqnot (hsub hq)

-- Distinct empty triangles of a crossing-free graph have disjoint interiors.
/-- **Disjoint interiors of empty faces.** Empty faces on different vertex sets have disjoint
interiors in a crossing-free general-position drawing. -/
public theorem EmptyTri.interior_disjoint {V : Type*} [DecidableEq V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hnc : EdgeCompatible pts T)
    {a b c a' b' c' : V}
    (h1 : EmptyTri pts T a b c)
    (h2 : EmptyTri pts T a' b' c')
    (hne : ({a, b, c} : Finset (V)) ≠ {a', b', c'}) :
    interior (convexHull ℝ {pts a, pts b, pts c}) ∩
      interior (convexHull ℝ {pts a', pts b',
        pts c'}) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hz1, hz2⟩
  have hex : ∃ w ∈ ({a', b', c'} : Finset (V)), w ∉ ({a, b, c} : Finset (V)) := by
    by_contra hall
    push Not at hall
    have hsub : ({a', b', c'} : Finset (V)) ⊆ {a, b, c} := hall
    have ⟨hab, hbc, hac⟩ := h1.distinct
    have ⟨hab', hbc', hac'⟩ := h2.distinct
    have hc1 : ({a, b, c} : Finset (V)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab, hbc, hac]
    have hc2 : ({a', b', c'} : Finset (V)).card = 3 := by
      simp [Finset.card_insert_of_notMem, hab', hbc', hac']
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨w, hw2, hw1⟩ := hex
  have hw1_not : pts w ∉ convexHull ℝ {pts a, pts b, pts c} := by
    have hwa : w ≠ a := fun h => hw1 (by subst h; simp)
    have hwb : w ≠ b := fun h => hw1 (by subst h; simp)
    have hwc : w ≠ c := fun h => hw1 (by subst h; simp)
    exact h1.not_mem_closed_of_ne hgp hwa hwb hwc
  have hw1_int : pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c}) :=
    fun hi => hw1_not (interior_subset hi)
  obtain ⟨t, ht0, ht1, _, hzt, hzb⟩ := segment_exit_from_interior h1.1.ne' hz1 hw1_int
  set q := (1 - t) • z + t • pts w
  have htlt : t < 1 := by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · exfalso; apply hw1_not; simpa [q] using hzt
    · exact hlt
  have hq2 : q ∈ interior (convexHull ℝ {pts a', pts b', pts c'}) := by
    have ⟨ha'1, ha'2, ha'3⟩ := (mem_triangle_iff_bary h2.1.ne').2.mp hz2
    have hwm : pts w ∈ convexHull ℝ {pts a', pts b', pts c'} := by
      apply subset_convexHull ℝ
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw2
      rcases hw2 with rfl | rfl | rfl <;> simp
    have ⟨hw'1, hw'2, hw'3⟩ := (mem_triangle_iff_bary h2.1.ne').1.mp hwm
    have hsum : (1 - t) + t = 1 := by ring
    rw [(mem_triangle_iff_bary h2.1.ne').2]
    change 0 < bary1 _ _ _ ((1 - t) • z + t • pts w) ∧
      0 < bary2 _ _ _ ((1 - t) • z + t • pts w) ∧
      0 < bary3 _ _ _ ((1 - t) • z + t • pts w)
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
  have hme := mem_edge_of_bary_zero h1.1.ne' hzt
  rcases hzb with hb1 | hb2 | hb3
  · have hno := h2.no_edge_meets_interior hgp hnc h1.2.2.1
    exact Set.eq_empty_iff_forall_notMem.mp hno q ⟨hme.1 hb1, hq2⟩
  · have hno := h2.no_edge_meets_interior hgp hnc h1.2.2.2.1
    exact Set.eq_empty_iff_forall_notMem.mp hno q
      ⟨segment_symm ℝ (pts a) (pts c) ▸ hme.2.1 hb2, hq2⟩
  · have hno := h2.no_edge_meets_interior hgp hnc h1.2.1
    exact Set.eq_empty_iff_forall_notMem.mp hno q ⟨hme.2.2 hb3, hq2⟩

end PlanarQueueNumber.Geometry.Faces
