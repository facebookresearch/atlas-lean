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

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.FirstCrossing
public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.BoundaryExit

/-! # Visible neighbors in convex cones -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **A neighbor in the visibility cone.** In a maximal general-position drawing, a visible
interior point of an edge and an endpoint in a convex cone yield a neighbor in the cone when the
viewpoint, point and endpoint are noncollinear. -/
public theorem exists_adj_in_cone {V : Type*} [Fintype V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hT : Maximal (EdgeCompatible pts) T) (a : V) (U : Set (ℝ × ℝ))
    (hUconv : Convex ℝ U)
    (hUcone : ∀ x ∈ U, ∀ t : ℝ, 0 < t → pts a + t • (x - pts a) ∈ U)
    (k : ℕ) :
    ∀ (p u v : V) (q : ℝ × ℝ),
      T.Adj u v → (p = u ∨ p = v) →
      pts p ∈ U → q ∈ U →
      cross (q - pts a) (pts p - pts a) ≠ 0 →
      q ∈ openSegment ℝ (pts u) (pts v) →
      (∀ x y : V, T.Adj x y →
        segment ℝ (pts x) (pts y) ∩
          openSegment ℝ (pts a) q = ∅) →
      (open scoped Classical in (Finset.univ.filter fun w : V =>
        pts w ∈
          interior (convexHull ℝ {pts a, q, pts p})).card) = k →
      ∃ c : V, T.Adj a c ∧ pts c ∈ U := by
  classical
  have hnc : EdgeCompatible pts T := hT.prop
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro p u v q huv hpuv hpU hqU hcross hquv hnoaq hcard
    by_cases hap_adj : T.Adj a p
    · exact ⟨p, hap_adj, hpU⟩
    · have hap : a ≠ p := by
        rintro rfl; simp [cross] at hcross
      obtain ⟨x, y, hxy, hcr, ht0, ht1, hq'xy, hnoaq'⟩ :=
        exists_min_crossing_edge hgp hT hap hap_adj
      set t' := crossParam (pts a) (pts p) (pts x) (pts y)
      let q' := (1 - t') • pts a + t' • pts p
      have hb2_ne : ∀ w : V, bary2 (pts a) q (pts p) (pts w) =
          -Orient pts a p w / cross (q - pts a) (pts p - pts a) := by
        intro w
        dsimp only [bary2, Orient]
        congr 1
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hstr : Straddles (bary2 (pts a) q (pts p) (pts x))
          (bary2 (pts a) q (pts p) (pts y)) := by
        rw [hb2_ne x, hb2_ne y]
        rcases lt_or_gt_of_ne hcross with hneg | hpos
        · rcases hcr.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inl ⟨div_pos_of_neg_of_neg (by linarith) hneg,
              div_neg_of_pos_of_neg (by linarith) hneg⟩
          · exact Or.inr ⟨div_neg_of_pos_of_neg (by linarith) hneg,
              div_pos_of_neg_of_neg (by linarith) hneg⟩
        · rcases hcr.2 with ⟨hx, hy⟩ | ⟨hx, hy⟩
          · exact Or.inr ⟨div_neg_of_neg_of_pos (by linarith) hpos,
              div_pos (by linarith) hpos⟩
          · exact Or.inl ⟨div_pos (by linarith) hpos,
              div_neg_of_neg_of_pos (by linarith) hpos⟩
      have hex_pos : ∃ w : V, (w = x ∨ w = y) ∧ 0 < bary2 (pts a) q (pts p) (pts w) := by
        rcases hstr with ⟨hx, _⟩ | ⟨_, hy⟩
        · exact ⟨x, Or.inl rfl, hx⟩
        · exact ⟨y, Or.inr rfl, hy⟩
      obtain ⟨w, hwxy, hw2⟩ := hex_pos
      have hwin : pts w ∈ interior (convexHull ℝ {pts a, q, pts p}) := by
        by_contra hwout
        have hq'b : bary1 (pts a) q (pts p) q' = 1 - t' ∧ bary2 (pts a) q (pts p) q' = 0 ∧
            bary3 (pts a) q (pts p) q' = t' := by
          have hq'c : (1 - t') • pts a + (0 : ℝ) • q + t' • pts p = q' := by simp [q']
          have hbary := bary_unique hcross (by ring) hq'c
          exact ⟨hbary.1.symm, hbary.2.1.symm, hbary.2.2.symm⟩
        obtain ⟨z, hzq'w, hz2, hzedge⟩ := segment_exit_from_ac_edge hcross
          (by linarith : 0 < bary1 (pts a) q (pts p) q') hq'b.2.1
          (by linarith : 0 < bary3 (pts a) q (pts p) q') hw2 hwout
        have hz_xy : z ∈ segment ℝ (pts x) (pts y) := by
          have hconv := convex_segment (𝕜 := ℝ) (pts x) (pts y)
          have hq'seg : q' ∈ segment ℝ (pts x) (pts y) := openSegment_subset_segment ℝ _ _ hq'xy
          have hwseg : pts w ∈ segment ℝ (pts x) (pts y) := by
            rcases hwxy with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          exact hconv.segment_subset hq'seg hwseg hzq'w
        have hne_edges : s(x, y) ≠ s(u, v) := by
          intro he
          have hp_in : p ∈ s(u, v) := by rcases hpuv with rfl | rfl <;> simp
          rw [← he] at hp_in
          rcases Sym2.mem_iff.mp hp_in with rfl | rfl
          · exact hcr.distinct.2.2.2.2.1 rfl
          · exact hcr.distinct.2.2.2.2.2 rfl
        have hq_not_end : q ∉ ({pts u, pts v} : Set (ℝ × ℝ)) := by
          obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
          have huv' : pts u ≠ pts v := fun he => T.ne_of_adj huv (hgp.1 he)
          rintro (hqu | hqv)
          · have h0 : β • (pts v - pts u) = 0 := by
              have : q - pts u = β • (pts v - pts u) := by
                have hα' : α = 1 - β := by linarith
                rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
              rw [← this, hqu, sub_self]
            exact huv'.symm (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hβ.ne'))
          · have h0 : α • (pts u - pts v) = 0 := by
              have : q - pts v = α • (pts u - pts v) := by
                have hβ' : β = 1 - α := by linarith
                rw [← hqc, hβ']; apply Prod.ext <;> simp <;> ring
              rw [← this, hqv, sub_self]
            exact huv' (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hα.ne'))
        rcases hzedge with hzaq | hzqp
        · obtain ⟨α, β, hα, hβ, hαβ, hzc⟩ := hzaq
          rcases eq_or_lt_of_le hα with rfl | hαpos
          · have hβ1 : β = 1 := by linarith
            subst hβ1
            have hzq : z = q := by simpa using hzc.symm
            have hsub := hnc hxy huv hne_edges
            rw [segment_eq_segment, segment_eq_segment] at hsub
            have hzmem := hsub ⟨hz_xy, hzq ▸ openSegment_subset_segment ℝ _ _ hquv⟩
            exact hq_not_end (hzq ▸ hzmem.2)
          · rcases eq_or_lt_of_le hβ with rfl | hβpos
            · have hα1 : α = 1 := by linarith
              subst hα1
              have hza : z = pts a := by simpa using hzc.symm
              rw [hza, (bary_left hcross).2.1] at hz2
              linarith
            · exact Set.eq_empty_iff_forall_notMem.mp (hnoaq x y hxy) z
                ⟨hz_xy, α, β, hαpos, hβpos, hαβ, hzc⟩
        · have hz_uv : z ∈ segment ℝ (pts u) (pts v) := by
            have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
            have hpseg : pts p ∈ segment ℝ (pts u) (pts v) := by
              rcases hpuv with rfl | rfl
              · exact left_mem_segment ℝ _ _
              · exact right_mem_segment ℝ _ _
            exact hconv.segment_subset (openSegment_subset_segment ℝ _ _ hquv) hpseg hzqp
          have hsub := hnc hxy huv hne_edges
          rw [segment_eq_segment, segment_eq_segment] at hsub
          have hzmem := hsub ⟨hz_xy, hz_uv⟩
          -- For any `r ≠ p`, if `q ∈ openSegment(p, r)` and `z ∈ segment(q, p)`, then `z ≠ pts r`.
          have hne_other : ∀ r : V, r ≠ p →
              q ∈ openSegment ℝ (pts p) (pts r) → z ≠ pts r := by
            intro r hrp hqpr hzr
            obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hqpr
            obtain ⟨c1, c2, hc1, hc2, hc12, hzc⟩ := hzqp
            have h0 : (c1 * α + c2) • (pts p - pts r) = 0 := by
              have hβ' : β = 1 - α := by linarith
              have hc1' : c1 = 1 - c2 := by linarith
              have : z - pts r = (c1 * α + c2) • (pts p - pts r) := by
                rw [← hzc, ← hqc, hβ', hc1']
                apply Prod.ext <;> simp <;> ring
              rw [← this, hzr, sub_self]
            have hpos : 0 < c1 * α + c2 := by
              rcases eq_or_lt_of_le hc2 with rfl | hc2'
              · have hc11 : c1 = 1 := by linarith
                subst hc11; linarith
              · nlinarith
            exact hrp.symm (hgp.1 (sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hpos.ne')))
          have hzp : z = pts p := by
            rcases hpuv with hpu | hpv
            · subst u
              rcases hzmem.2 with hzp' | hzv
              · exact hzp'
              · exact (hne_other v (T.ne_of_adj huv).symm hquv hzv).elim
            · subst v
              rcases hzmem.2 with hzu | hzp'
              · exact (hne_other u (T.ne_of_adj huv)
                  (openSegment_symm ℝ (pts u) (pts p) ▸ hquv) hzu).elim
              · exact hzp'
          rw [hzp] at hzmem
          rcases hzmem.1 with h' | h'
          · exact hcr.distinct.2.2.2.2.1 (hgp.1 h')
          · exact hcr.distinct.2.2.2.2.2 (hgp.1 h')
      have hq'U : q' ∈ U := by
        have hq'eq : q' = pts a + t' • (pts p - pts a) := by
          dsimp only [q']; apply Prod.ext <;> simp <;> ring
        rw [hq'eq]
        exact hUcone (pts p) hpU t' ht0
      have hwU : pts w ∈ U := by
        have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary hcross).2.mp hwin
        have hsum := bary_sum hcross (pts w)
        have hcomb := bary_comb hcross (pts w)
        let s := bary2 (pts a) q (pts p) (pts w) + bary3 (pts a) q (pts p) (pts w)
        have hs : 0 < s := by linarith
        let m := (bary2 (pts a) q (pts p) (pts w) / s) • q +
          (bary3 (pts a) q (pts p) (pts w) / s) • pts p
        have hmU : m ∈ U :=
          hUconv hqU hpU (div_nonneg h2.le hs.le) (div_nonneg h3.le hs.le)
            (by rw [← add_div, div_self hs.ne'])
        have hweq : pts w = pts a + s • (m - pts a) := by
          rw [← hcomb]
          have hb1 : bary1 (pts a) q (pts p) (pts w) = 1 - s := by linarith
          dsimp only [m]
          apply Prod.ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul, hb1] <;>
            field_simp [hs.ne'] <;> dsimp only [s] <;> ring
        rw [hweq]
        exact hUcone m hmU s hs
      have hcross' : cross (q' - pts a) (pts w - pts a) ≠ 0 := by
        have hce : cross (q' - pts a) (pts w - pts a) = t' * Orient pts a p w := by
          dsimp only [q', Orient, cross]
          simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
            Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hce]
        have hwo : Orient pts a p w ≠ 0 := by
          rcases hwxy with rfl | rfl
          · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
          · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
        exact mul_ne_zero ht0.ne' hwo
      have hsub_tri : convexHull ℝ {pts a, q', pts w} ⊆ convexHull ℝ {pts a, q, pts p} := by
        apply convexHull_min _ (convex_convexHull ℝ _)
        rintro z (rfl | rfl | rfl)
        · exact subset_convexHull ℝ _ (by simp)
        · have hconv := convex_convexHull ℝ ({pts a, q, pts p} : Set (ℝ × ℝ))
          exact hconv (subset_convexHull ℝ _ (by simp)) (subset_convexHull ℝ _ (by simp))
            (by linarith) ht0.le (by ring)
        · exact interior_subset hwin
      have hsub_fin : (Finset.univ.filter fun z : V =>
          pts z ∈ interior (convexHull ℝ {pts a, q', pts w})) ⊂
          (Finset.univ.filter fun z : V =>
            pts z ∈ interior (convexHull ℝ {pts a, q, pts p})) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun z hz => Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, interior_mono hsub_tri (Finset.mem_filter.mp hz).2⟩, ?_⟩
        intro heq
        have hw_in' : pts w ∈ interior (convexHull ℝ {pts a, q', pts w}) := by
          have : w ∈ Finset.univ.filter (fun z : V =>
              pts z ∈ interior (convexHull ℝ {pts a, q', pts w})) :=
            heq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwin⟩
          exact (Finset.mem_filter.mp this).2
        have h3pos := ((mem_triangle_iff_bary hcross').2.mp hw_in').1
        rw [(bary_right hcross').1] at h3pos
        linarith
      have hlt : (Finset.univ.filter fun z : V =>
          pts z ∈ interior (convexHull ℝ {pts a, q', pts w})).card < k :=
        hcard ▸ Finset.card_lt_card hsub_fin
      exact ih _ hlt w x y q' hxy hwxy hwU hq'U hcross' hq'xy hnoaq' rfl

end PlanarQueueNumber.Geometry.Faces
