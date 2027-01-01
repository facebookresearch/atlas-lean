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

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.LeftNeighbor

/-! # An empty triangle on the populated side of an edge -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **Empty triangular face.** A positively oriented three-clique whose open triangle contains no
placed vertex. -/
public def EmptyTri {V : Type*} (pts : V → ℝ × ℝ) (T : SimpleGraph V) (a b c : V) : Prop :=
  0 < Orient pts a b c ∧ T.Adj a b ∧ T.Adj b c ∧ T.Adj c a ∧
    ∀ w : V, pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c})

-- On the populated left side of an edge in a maximal general-position drawing, the empty face's
-- third corner is the first left-hand neighbor in counterclockwise order about the starting
-- vertex.
public theorem exists_emptyTri_left_first {V : Type*} [Finite V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hT : Maximal (EdgeCompatible pts) T) {a b : V} (hab : T.Adj a b)
    (hpop : ∃ p : V, 0 < Orient pts a b p) :
    ∃ c : V, EmptyTri pts T a b c ∧
      ∀ w, T.Adj a w → 0 < Orient pts a b w → w ≠ c → 0 < Orient pts a c w := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have hnc : EdgeCompatible pts T := hT.prop
  obtain ⟨p₀, hp₀⟩ := hpop
  let N : Finset (V) := Finset.univ.filter fun c => T.Adj a c ∧ 0 < Orient pts a b c
  have hNne : N.Nonempty := by
    obtain ⟨c, hac, hco⟩ := exists_left_neighbor hgp hT hp₀
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac, hco⟩⟩
  have hex_min : ∀ (S : Finset (V)), S.Nonempty → S ⊆ N →
      ∃ c ∈ S, ∀ w ∈ S, w ≠ c → 0 < Orient pts a c w := by
    intro S
    induction S using Finset.induction with
    | empty => intro h; exact (Finset.not_nonempty_empty h).elim
    | @insert x s hx ih =>
      intro _ hsub
      rcases s.eq_empty_or_nonempty with rfl | hsne
      · exact ⟨x, by simp, fun w hw hwx => (hwx (Finset.mem_singleton.mp hw)).elim⟩
      · obtain ⟨m, hm, hmin⟩ := ih hsne (fun y hy => hsub (Finset.mem_insert_of_mem hy))
        have hxN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_self x s))).2
        have hmN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hm))).2
        have hxm : x ≠ m := fun h => hx (h ▸ hm)
        have hxa : a ≠ x := T.ne_of_adj hxN.1
        have hma : a ≠ m := T.ne_of_adj hmN.1
        rcases lt_or_gt_of_ne (orient_ne_zero hgp hma hxm.symm hxa) with hlt | hgt
        · have hxm_pos : 0 < Orient pts a x m := by rw [orient_swap_bc]; linarith
          refine ⟨x, Finset.mem_insert_self _ _, fun w hw hwx => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact (hwx rfl).elim
          · by_cases hwm : w = m
            · exact hwm ▸ hxm_pos
            · have hmw_pos := hmin w hws hwm
              have hwN := (Finset.mem_filter.mp (hsub (Finset.mem_insert_of_mem hws))).2
              have hpl : Orient pts a b m * Orient pts a x w =
                  Orient pts a b x * Orient pts a m w + Orient pts a b w * Orient pts a x m :=
                cross_plucker (pts b - pts a) (pts x - pts a) (pts m - pts a) (pts w - pts a)
              have hbm : 0 < Orient pts a b m := hmN.2
              have hbx : 0 < Orient pts a b x := hxN.2
              have hbw : 0 < Orient pts a b w := hwN.2
              nlinarith
        · refine ⟨m, Finset.mem_insert_of_mem hm, fun w hw hwm => ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hws
          · exact hgt
          · exact hmin w hws hwm
  obtain ⟨c, hcN, hcmin⟩ := hex_min N hNne (Finset.Subset.refl N)
  obtain ⟨hac, hco⟩ := (Finset.mem_filter.mp hcN).2
  -- Claim 1: `interior (convexHull ℝ {pts a, pts b, pts c})` contains no vertex.
  have hempty : ∀ w : V, pts w ∉ interior (convexHull ℝ {pts a, pts b, pts c}) := by
    intro w hwin
    let W : Set (ℝ × ℝ) :=
      {x | 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a)}
    have hWconv : Convex ℝ W := by
      intro x hx y hy r s hr hs hrs
      change 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a) at hx
      change 0 < cross (pts b - pts a) (y - pts a) ∧ 0 < cross (y - pts a) (pts c - pts a) at hy
      change 0 < cross (pts b - pts a) (r • x + s • y - pts a) ∧
        0 < cross (r • x + s • y - pts a) (pts c - pts a)
      have haff : cross (pts b - pts a) (r • x + s • y - pts a) =
          r * cross (pts b - pts a) (x - pts a) + s * cross (pts b - pts a) (y - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have haff2 : cross (r • x + s • y - pts a) (pts c - pts a) =
          r * cross (x - pts a) (pts c - pts a) + s * cross (y - pts a) (pts c - pts a) := by
        have hs' : s = 1 - r := by linarith
        simp only [hs', cross, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      refine ⟨?_, ?_⟩
      · rw [haff]
        rcases eq_or_lt_of_le hr with rfl | hr'
        · have hs1 : s = 1 := by linarith
          subst hs1; linarith [hy.1]
        · nlinarith [hx.1, hy.1]
      · rw [haff2]
        rcases eq_or_lt_of_le hr with rfl | hr'
        · have hs1 : s = 1 := by linarith
          subst hs1; linarith [hy.2]
        · nlinarith [hx.2, hy.2]
    have hWcone : ∀ x ∈ W, ∀ r : ℝ, 0 < r → pts a + r • (x - pts a) ∈ W := by
      intro x hx r hr
      change 0 < cross (pts b - pts a) (x - pts a) ∧ 0 < cross (x - pts a) (pts c - pts a) at hx
      change 0 < cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) ∧
        0 < cross (pts a + r • (x - pts a) - pts a) (pts c - pts a)
      have h1 : cross (pts b - pts a) (pts a + r • (x - pts a) - pts a) =
          r * cross (pts b - pts a) (x - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      have h2 : cross (pts a + r • (x - pts a) - pts a) (pts c - pts a) =
          r * cross (x - pts a) (pts c - pts a) := by
        simp only [cross, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      exact ⟨by rw [h1]; exact mul_pos hr hx.1, by rw [h2]; exact mul_pos hr hx.2⟩
    have htri_in_W : ∀ z ∈ interior (convexHull ℝ {pts a, pts b, pts c}), z ∈ W := by
      intro z hz
      have ⟨_, h2, h3⟩ := (mem_triangle_iff_bary hco.ne').2.mp hz
      have h2' : 0 < cross (pts a - pts c) (z - pts c) := by
        dsimp only [bary2] at h2
        exact (div_pos_iff_of_pos_right hco).mp h2
      have h3' : 0 < cross (pts b - pts a) (z - pts a) := by
        dsimp only [bary3] at h3
        exact (div_pos_iff_of_pos_right hco).mp h3
      have h2eq : cross (z - pts a) (pts c - pts a) = cross (pts a - pts c) (z - pts c) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      exact ⟨h3', h2eq ▸ h2'⟩
    have hno_W : ∀ c' : V, T.Adj a c' → pts c' ∉ W := by
      intro c' hac' hc'W
      have hc'N : c' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hac', hc'W.1⟩
      have hne : c' ≠ c := by
        intro he; subst he
        have : cross (pts c' - pts a) (pts c' - pts a) = 0 := by simp [cross]
        linarith [hc'W.2]
      have hgt := hcmin c' hc'N hne
      have hneg : Orient pts a c c' = -cross (pts c' - pts a) (pts c - pts a) := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      linarith [hc'W.2]
    have hna : ¬ T.Adj a w := fun haw => hno_W w haw (htri_in_W (pts w) hwin)
    have haw : a ≠ w := by
      rintro rfl
      have hbary := ((mem_triangle_iff_bary hco.ne').2.mp hwin).2.1
      rw [(bary_left hco.ne').2.1] at hbary; linarith
    obtain ⟨u, v, huv, hcr, ht0, ht1, hquv, hnoaq⟩ := exists_min_crossing_edge hgp hT haw hna
    set t := crossParam (pts a) (pts w) (pts u) (pts v)
    let q := (1 - t) • pts a + t • pts w
    have hq_in_tri : q ∈ interior (convexHull ℝ {pts a, pts b, pts c}) := by
      have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary hco.ne').2.mp hwin
      have hsum : (1 - t) + t = 1 := by ring
      rw [(mem_triangle_iff_bary hco.ne').2]
      dsimp only [q]
      rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum,
        (bary_left hco.ne').1, (bary_left hco.ne').2.1, (bary_left hco.ne').2.2]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    have hqW : q ∈ W := htri_in_W q hq_in_tri
    have hex_uv : ∃ p : V, (p = u ∨ p = v) ∧ pts p ∈ W := by
      by_contra hnone
      push Not at hnone
      have huW : pts u ∉ W := hnone u (Or.inl rfl)
      have hvW : pts v ∉ W := hnone v (Or.inr rfl)
      have hqseg : q ∈ segment ℝ (pts u) (pts v) := openSegment_subset_segment ℝ _ _ hquv
      obtain ⟨α, β, hα, hβ, hαβ, hqc⟩ := hquv
      have hq_b := (mem_triangle_iff_bary hco.ne').2.mp hq_in_tri
      have hb1_uv : 0 < bary1 (pts a) (pts b) (pts c) (pts u) ∨
          0 < bary1 (pts a) (pts b) (pts c) (pts v) := by
        by_contra hle
        push Not at hle
        have hq1 : bary1 (pts a) (pts b) (pts c) q =
            α * bary1 (pts a) (pts b) (pts c) (pts u) +
              β * bary1 (pts a) (pts b) (pts c) (pts v) := by
          dsimp only [q]; rw [← hqc, bary1_affine hαβ]
        nlinarith [hq_b.1]
      have hbad : ∀ x0 : V, (x0 = u ∨ x0 = v) →
          0 < bary1 (pts a) (pts b) (pts c) (pts x0) → pts x0 ∉ W → False := by
        intro x0 hx0 hx0b1 hx0W
        have hx0_not_int : pts x0 ∉ interior (convexHull ℝ {pts a, pts b, pts c}) :=
          fun hi => hx0W (htri_in_W _ hi)
        obtain ⟨s, hs0, hs1, _, hzs, hzb⟩ :=
          segment_exit_from_interior hco.ne' hq_in_tri hx0_not_int
        let r := (1 - s) • q + s • pts x0
        have hrb1 : 0 < bary1 (pts a) (pts b) (pts c) r := by
          dsimp only [r]
          rw [bary1_affine (by ring : (1 - s) + s = 1)]
          rcases eq_or_lt_of_le hs1 with rfl | hs1'
          · linarith
          · nlinarith [hq_b.1]
        have hr_uv : r ∈ segment ℝ (pts u) (pts v) := by
          have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
          have hx0seg : pts x0 ∈ segment ℝ (pts u) (pts v) := by
            rcases hx0 with rfl | rfl
            · exact left_mem_segment ℝ _ _
            · exact right_mem_segment ℝ _ _
          exact hconv hqseg hx0seg (by linarith) hs0.le (by ring)
        have hme := mem_edge_of_bary_zero hco.ne' hzs
        have hne_a : r ≠ pts a := fun hra =>
          not_mem_segment_of_ne hgp hcr.distinct.2.2.1 hcr.distinct.2.2.2.1 (hra ▸ hr_uv)
        have hhit_edge : ∀ e1 e2 : V, T.Adj e1 e2 →
            (e1 = a ∧ e2 = b ∨ e1 = a ∧ e2 = c) → r ∈ segment ℝ (pts e1) (pts e2) → False := by
          intro e1 e2 he12 hwhich hre
          have hne_ed : s(u, v) ≠ s(e1, e2) := by
            intro heq
            have ha_in : a ∈ s(e1, e2) := by rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
            rw [← heq] at ha_in
            rcases Sym2.mem_iff.mp ha_in with rfl | rfl
            · exact hcr.distinct.2.2.1 rfl
            · exact hcr.distinct.2.2.2.1 rfl
          have hsub := hnc huv he12 hne_ed
          rw [segment_eq_segment, segment_eq_segment] at hsub
          have hrmem := hsub ⟨hr_uv, hre⟩
          rcases hrmem.2 with hr1 | hr2
          · exact hne_a (by rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hr1)
          · rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rw [hr2, (bary_mid hco.ne').1] at hrb1; linarith
            · rw [hr2, (bary_right hco.ne').1] at hrb1; linarith
        rcases hzb with hb1 | hb2 | hb3
        · linarith
        · exact hhit_edge a c hac (Or.inr ⟨rfl, rfl⟩) (hme.2.1 hb2)
        · exact hhit_edge a b hab (Or.inl ⟨rfl, rfl⟩) (hme.2.2 hb3)
      rcases hb1_uv with hu1 | hv1
      · exact hbad u (Or.inl rfl) hu1 huW
      · exact hbad v (Or.inr rfl) hv1 hvW
    obtain ⟨p, hpuv, hpW⟩ := hex_uv
    have hcross : cross (q - pts a) (pts p - pts a) ≠ 0 := by
      have hce : cross (q - pts a) (pts p - pts a) = t * Orient pts a w p := by
        dsimp only [q, Orient, cross]
        simp only [Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
          Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hce]
      have ho : Orient pts a w p ≠ 0 := by
        rcases hpuv with rfl | rfl
        · rcases hcr.2 with ⟨h', _⟩ | ⟨h', _⟩ <;> linarith
        · rcases hcr.2 with ⟨_, h'⟩ | ⟨_, h'⟩ <;> linarith
      exact mul_ne_zero ht0.ne' ho
    obtain ⟨c', hac', hc'W⟩ :=
      exists_adj_in_cone hgp hT a W hWconv hWcone _ p u v q huv hpuv hpW hqW hcross hquv hnoaq rfl
    exact hno_W c' hac' hc'W
  -- Claim 2: `T.Adj b c`.
  have hbc : T.Adj b c := by
    by_contra hnbc
    have hbcne : b ≠ c := by rintro rfl; simp [Orient, cross] at hco
    obtain ⟨u, v, huv, hcr⟩ := ((isTriangulation_iff (T := T) hgp).mp hT).2 b c hbcne hnbc
    have hspec := crossParam_spec hcr.1 hcr.2
    set t := crossParam (pts b) (pts c) (pts u) (pts v)
    set s := crossParam (pts u) (pts v) (pts b) (pts c)
    let q := (1 - t) • pts b + t • pts c
    have hq_uv : q ∈ segment ℝ (pts u) (pts v) :=
      ⟨1 - s, s, by linarith [hspec.2.2.2.1], hspec.2.2.1.le, by ring, hspec.2.2.2.2.symm⟩
    have hstr : Straddles (bary1 (pts a) (pts b) (pts c) (pts u))
        (bary1 (pts a) (pts b) (pts c) (pts v)) := by
      have h1 : ∀ x : V, bary1 (pts a) (pts b) (pts c) (pts x) =
          Orient pts b c x / Orient pts a b c := fun _ => rfl
      rw [h1 u, h1 v]
      rcases hcr.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Or.inl ⟨div_pos hu hco, div_neg_of_neg_of_pos hv hco⟩
      · exact Or.inr ⟨div_neg_of_neg_of_pos hu hco, div_pos hv hco⟩
    have hex_w : ∃ w : V, (w = u ∨ w = v) ∧ 0 < bary1 (pts a) (pts b) (pts c) (pts w) := by
      rcases hstr with ⟨hu, _⟩ | ⟨_, hv⟩
      · exact ⟨u, Or.inl rfl, hu⟩
      · exact ⟨v, Or.inr rfl, hv⟩
    obtain ⟨w, hwuv, hwb1⟩ := hex_w
    have hwa : w ≠ a := by
      intro hwa_eq
      subst w
      have hex_other : ∃ w' : V, T.Adj a w' ∧ q ∈ openSegment ℝ (pts a) (pts w') := by
        rcases hwuv with hau | hav
        · subst u
          exact ⟨v, huv, 1 - s, s, by linarith [hspec.2.2.2.1], hspec.2.2.1, by ring,
            hspec.2.2.2.2.symm⟩
        · subst v
          exact ⟨u, huv.symm, s, 1 - s, hspec.2.2.1, by linarith [hspec.2.2.2.1], by ring,
            by rw [add_comm]; exact hspec.2.2.2.2.symm⟩
      obtain ⟨w', haw', α, β, hα, hβ, hαβ, hqc⟩ := hex_other
      have hob : β * Orient pts a b w' = t * Orient pts a b c := by
        have h1 : q - pts a = β • (pts w' - pts a) := by
          have hα' : α = 1 - β := by linarith
          rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
        have h2 : q - pts a = (1 - t) • (pts b - pts a) + t • (pts c - pts a) := by
          dsimp only [q]; apply Prod.ext <;> simp <;> ring
        have h3 := congrArg (cross (pts b - pts a)) (h1.symm.trans h2)
        simp only [Orient, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h3 ⊢
        linarith
      have hoc : β * Orient pts a c w' = -(1 - t) * Orient pts a b c := by
        have h1 : q - pts a = β • (pts w' - pts a) := by
          have hα' : α = 1 - β := by linarith
          rw [← hqc, hα']; apply Prod.ext <;> simp <;> ring
        have h2 : q - pts a = (1 - t) • (pts b - pts a) + t • (pts c - pts a) := by
          dsimp only [q]; apply Prod.ext <;> simp <;> ring
        have h3 := congrArg (cross (pts c - pts a)) (h1.symm.trans h2)
        simp only [Orient, cross, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
          smul_eq_mul] at h3 ⊢
        linarith
      have hbw'_pos : 0 < Orient pts a b w' := by nlinarith [hspec.1, hco]
      have hcw'_neg : Orient pts a c w' < 0 := by nlinarith [hspec.2.1, hco]
      have hw'N : w' ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, haw', hbw'_pos⟩
      have hw'ne : w' ≠ c := by rintro rfl; simp [Orient, cross] at hcw'_neg
      linarith [hcmin w' hw'N hw'ne]
    have hbac : cross (pts a - pts b) (pts c - pts b) ≠ 0 := by
      have : cross (pts a - pts b) (pts c - pts b) = -Orient pts a b c := by
        simp only [Orient, cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [this]; linarith
    have hset_bac : ({pts b, pts a, pts c} : Set (ℝ × ℝ)) = {pts a, pts b, pts c} := by
      ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have hqb_bac : bary1 (pts b) (pts a) (pts c) q = 1 - t ∧
        bary2 (pts b) (pts a) (pts c) q = 0 ∧ bary3 (pts b) (pts a) (pts c) q = t := by
      have hqc : (1 - t) • pts b + (0 : ℝ) • pts a + t • pts c = q := by simp [q]
      have hbary := bary_unique hbac (by ring) hqc
      exact ⟨hbary.1.symm, hbary.2.1.symm, hbary.2.2.symm⟩
    have hwb2_bac : bary2 (pts b) (pts a) (pts c) (pts w) =
        bary1 (pts a) (pts b) (pts c) (pts w) := by
      dsimp only [bary2, bary1]
      have hnum : cross (pts b - pts c) (pts w - pts c) =
          -cross (pts c - pts b) (pts w - pts b) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      have hden : cross (pts a - pts b) (pts c - pts b) =
          -cross (pts b - pts a) (pts c - pts a) := by
        simp only [cross, Prod.fst_sub, Prod.snd_sub]; ring
      rw [hnum, hden, neg_div_neg_eq]
    obtain ⟨z, hzqw, hz2, hzedge⟩ := segment_exit_from_ac_edge hbac
      (by linarith [hspec.2.1] : 0 < bary1 (pts b) (pts a) (pts c) q)
      hqb_bac.2.1
      (by linarith [hspec.1] : 0 < bary3 (pts b) (pts a) (pts c) q)
      (hwb2_bac ▸ hwb1)
      (hset_bac ▸ hempty w)
    have hz_uv : z ∈ segment ℝ (pts u) (pts v) := by
      have hconv := convex_segment (𝕜 := ℝ) (pts u) (pts v)
      have hwseg : pts w ∈ segment ℝ (pts u) (pts v) := by
        rcases hwuv with rfl | rfl
        · exact left_mem_segment ℝ _ _
        · exact right_mem_segment ℝ _ _
      exact hconv.segment_subset hq_uv hwseg hzqw
    have hne_a : z ≠ pts a := by
      intro hza
      have ha_uv : a = u ∨ a = v := by
        by_contra hnot
        push Not at hnot
        exact not_mem_segment_of_ne hgp hnot.1 hnot.2 (hza ▸ hz_uv)
      have ha1 : bary1 (pts a) (pts b) (pts c) (pts a) = 1 := (bary_left hco.ne').1
      rcases ha_uv with hau | hav
      · subst u
        rcases hwuv with h | h
        · exact hwa h
        · subst w
          rcases hstr with ⟨_, hvneg⟩ | ⟨huneg, _⟩
          · linarith
          · linarith
      · subst v
        rcases hwuv with h | h
        · subst w
          rcases hstr with ⟨_, hvneg⟩ | ⟨huneg, _⟩
          · linarith
          · linarith
        · exact hwa h
    have hhit : ∀ e1 e2 : V, T.Adj e1 e2 →
        (e1 = b ∧ e2 = a ∨ e1 = a ∧ e2 = c) → z ∈ segment ℝ (pts e1) (pts e2) → False := by
      intro e1 e2 he12 hwhich hze
      have hne_ed : s(u, v) ≠ s(e1, e2) := by
        intro heq
        rcases hwhich with ⟨he1, he2⟩ | ⟨he1, he2⟩
        · subst e1; subst e2
          have hb_in : b ∈ s(u, v) := heq ▸ by simp
          rcases Sym2.mem_iff.mp hb_in with rfl | rfl
          · exact hcr.distinct.2.2.1 rfl
          · exact hcr.distinct.2.2.2.1 rfl
        · subst e1; subst e2
          have hc_in : c ∈ s(u, v) := heq ▸ by simp
          rcases Sym2.mem_iff.mp hc_in with rfl | rfl
          · exact hcr.distinct.2.2.2.2.1 rfl
          · exact hcr.distinct.2.2.2.2.2 rfl
      have hsub := hnc huv he12 hne_ed
      rw [segment_eq_segment, segment_eq_segment] at hsub
      have hzmem := hsub ⟨hz_uv, hze⟩
      rcases hwhich with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hzmem.2 with hz1' | hz2'
        · rw [hz1', (bary_left hbac).2.1] at hz2; linarith
        · exact hne_a hz2'
      · rcases hzmem.2 with hz1' | hz2'
        · exact hne_a hz1'
        · rw [hz2', (bary_right hbac).2.1] at hz2; linarith
    rcases hzedge with hzba | hzac
    · exact hhit b a hab.symm (Or.inl ⟨rfl, rfl⟩) hzba
    · exact hhit a c hac (Or.inr ⟨rfl, rfl⟩) hzac
  exact ⟨c, ⟨hco, hab, hbc, hac.symm, hempty⟩, fun w haw how =>
    hcmin w (Finset.mem_filter.mpr ⟨Finset.mem_univ w,haw,how⟩)⟩

/-- **Existence of a left face.** Every edge of a maximal finite general-position drawing has an
empty triangle on its left if there is a vertex on that side. -/
public theorem exists_emptyTri_left {V : Type*} [Finite V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V} (hT : Maximal (EdgeCompatible pts) T)
    {a b : V} (hab : T.Adj a b) (hpop : ∃ p : V, 0 < Orient pts a b p) :
    ∃ c : V, EmptyTri pts T a b c := by
  let finiteV : Fintype V := Fintype.ofFinite V
  obtain ⟨c,hc,_⟩ := exists_emptyTri_left_first hgp hT hab hpop
  exact ⟨c,hc⟩

end PlanarQueueNumber.Geometry.Faces
