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

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.Compatibility
public import Mathlib.Data.Finset.Max

/-! # The first obstruction to a missing straight-line edge -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **First crossing of a missing edge.** In a maximal general-position drawing, every missing
edge between distinct vertices first meets an existing edge at an interior point of both segments.
-/
public theorem exists_min_crossing_edge {V : Type*} [Finite V] {pts : V → ℝ × ℝ}
    (hgp : GeneralPosition pts) {T : SimpleGraph V}
    (hT : Maximal (EdgeCompatible pts) T) {a p : V} (hap : a ≠ p) (hna : ¬ T.Adj a p) :
    ∃ (u v : V), T.Adj u v ∧ Crosses pts a p u v ∧
      let t := crossParam (pts a) (pts p)
        (pts u) (pts v)
      let q := (1 - t) • pts a + t • pts p
      0 < t ∧ t < 1 ∧ q ∈ openSegment ℝ (pts u) (pts v) ∧
      ∀ (x y : V), T.Adj x y →
        segment ℝ (pts x) (pts y) ∩
          openSegment ℝ (pts a) q = ∅ := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  let S : Finset (V × V) :=
    Finset.univ.filter fun e => T.Adj e.1 e.2 ∧ Crosses pts a p e.1 e.2
  have hSne : S.Nonempty := by
    obtain ⟨u, v, huv, hcr⟩ := ((isTriangulation_iff (T := T) hgp).mp hT).2 a p hap hna
    exact ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv, hcr⟩⟩
  obtain ⟨⟨u, v⟩, huvS, hmin⟩ :=
    S.exists_min_image (fun e => crossParam (pts a) (pts p) (pts e.1) (pts e.2)) hSne
  obtain ⟨huv, hcr⟩ := (Finset.mem_filter.mp huvS).2
  have hspec := crossParam_spec hcr.1 hcr.2
  set t := crossParam (pts a) (pts p) (pts u) (pts v)
  set s := crossParam (pts u) (pts v) (pts a) (pts p)
  let q := (1 - t) • pts a + t • pts p
  have ht0 : 0 < t := hspec.1
  have ht1 : t < 1 := hspec.2.1
  have hs0 : 0 < s := hspec.2.2.1
  have hs1 : s < 1 := hspec.2.2.2.1
  have hqeq : q = (1 - s) • pts u + s • pts v := hspec.2.2.2.2
  refine ⟨u, v, huv, hcr, ht0, ht1, ⟨1 - s, s, by linarith, hs0, by ring, hqeq.symm⟩, ?_⟩
  intro x y hxy
  refine Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨hzxy, hzaq⟩
  obtain ⟨α, β, hα, hβ, hαβ, hzq⟩ := hzaq
  have hz_ap : z = (1 - β * t) • pts a + (β * t) • pts p := by
    have hα' : α = 1 - β := by linarith
    rw [← hzq, hα']
    apply Prod.ext <;> simp <;> ring
  have hβt0 : 0 < β * t := mul_pos hβ ht0
  have hβt_lt : β * t < t := by nlinarith
  have hβt1 : β * t < 1 := hβt_lt.trans ht1
  have hzap_seg : z ∈ segment ℝ (pts a) (pts p) :=
    ⟨1 - β * t, β * t, by linarith, hβt0.le, by ring, hz_ap.symm⟩
  have hxy' : x ≠ y := T.ne_of_adj hxy
  have hz_ne_a : z ≠ pts a := by
    intro hza
    have h0 : (β * t) • (pts p - pts a) = 0 := by
      have : z - pts a = (β * t) • (pts p - pts a) := by
        rw [hz_ap]; apply Prod.ext <;> simp <;> ring
      rw [← this, hza, sub_self]
    have hpa : pts p - pts a = 0 := (smul_eq_zero.mp h0).resolve_left hβt0.ne'
    exact hap (hgp.1 (sub_eq_zero.mp hpa)).symm
  have hz_ne_p : z ≠ pts p := by
    intro hzp
    have h0 : (1 - β * t) • (pts a - pts p) = 0 := by
      have : z - pts p = (1 - β * t) • (pts a - pts p) := by
        rw [hz_ap]; apply Prod.ext <;> simp <;> ring
      rw [← this, hzp, sub_self]
    have hap' : pts a - pts p = 0 := (smul_eq_zero.mp h0).resolve_left (by linarith)
    exact hap (hgp.1 (sub_eq_zero.mp hap'))
  have hdisj : x ≠ a ∧ x ≠ p ∧ y ≠ a ∧ y ≠ p := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hxa; subst x
      by_cases hyp : y = p
      · subst y; exact hna hxy
      · exact hz_ne_a (segment_inter_shared_endpoint hgp hap hxy' (Ne.symm hyp) ⟨hzap_seg, hzxy⟩)
    · intro hxp; subst x
      by_cases hya : y = a
      · subst y; exact hna hxy.symm
      · rw [segment_symm ℝ (pts a) (pts p)] at hzap_seg
        exact hz_ne_p (segment_inter_shared_endpoint hgp hap.symm hxy' (Ne.symm hya)
          ⟨hzap_seg, hzxy⟩)
    · intro hya; subst y
      by_cases hxp : x = p
      · subst x; exact hna hxy.symm
      · rw [segment_symm ℝ (pts x) (pts a)] at hzxy
        exact hz_ne_a (segment_inter_shared_endpoint hgp hap hxy'.symm (Ne.symm hxp)
          ⟨hzap_seg, hzxy⟩)
    · intro hyp; subst y
      by_cases hxa : x = a
      · subst x; exact hna hxy
      · rw [segment_symm ℝ (pts a) (pts p)] at hzap_seg
        rw [segment_symm ℝ (pts x) (pts p)] at hzxy
        exact hz_ne_p (segment_inter_shared_endpoint hgp hap.symm hxy'.symm (Ne.symm hxa)
          ⟨hzap_seg, hzxy⟩)
  have hcr_xy : Crosses pts a p x y :=
    (segment_inter_nonempty_iff_crosses hgp hdisj.1.symm hdisj.2.2.1.symm
      hdisj.2.1.symm hdisj.2.2.2.symm).mp ⟨z, hzap_seg, hzxy⟩
  obtain ⟨r1, r2, _, _, hr12, hzxy_comb⟩ := hzxy
  have heq_t : β * t = crossParam (pts a) (pts p) (pts x) (pts y) := by
    apply crossParam_unique hcr_xy.1 (s := r2)
    have hr1' : r1 = 1 - r2 := by linarith
    rw [← hz_ap, ← hzxy_comb, hr1']
  have hle_min := hmin (x, y) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy, hcr_xy⟩)
  linarith

end PlanarQueueNumber.Geometry.Faces
