/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.StripChain.Traversal

/-!
# Local passages and distant segments on a board
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain

open Tiles
open PartitionIntoCliquesCubicPlanar.Hardness (realPt)

variable {m : ℕ} {x y z : Z}

private theorem index_ne (hm : 1000 ≤ m) (hx : Box ((m : ℤ) / 2) x)
    (hy : Box ((m : ℤ) / 2) y) (hne : x ≠ y) : index m x ≠ index m y := by
  intro h
  have h₁ := abs_le.mp hx.2
  have h₂ := abs_le.mp hy.2
  unfold index at h
  have he : x.1 = y.1 := by
    rcases lt_trichotomy x.1 y.1 with e | e | e
    · have ht := mul_le_mul_of_nonneg_left (show x.1 + 1 ≤ y.1 by omega)
        (show 0 ≤ 2 * (m : ℤ) by positivity)
      rw [mul_add, mul_one] at ht
      omega
    · exact e
    · have ht := mul_le_mul_of_nonneg_left (show y.1 + 1 ≤ x.1 by omega)
        (show 0 ≤ 2 * (m : ℤ) by positivity)
      rw [mul_add, mul_one] at ht
      omega
  rw [he] at h
  exact hne (Prod.ext he (add_left_cancel h))

private theorem shifted (hm : 1000 ≤ m) (he : Estimates m (scale m))
    (hx : Box ((m : ℤ) / 2) x) (hy : Box ((m : ℤ) / 2) y) (hz : Box ((m : ℤ) / 2) z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) :
    let t := tri (coarse m x) (coarse m y) (coarse m z)
    t ≠ 0 ∧ (0 < tri x y z → 0 < t) ∧ (tri x y z < 0 → t < 0) := by
  have hb : (m : ℤ) / 2 ≤ m := by omega
  obtain ⟨hne, h⟩ := he.coarseTurn x y z (hx.mono hb) (hy.mono hb) (hz.mono hb)
    (index_ne hm hx hy hxy) (index_ne hm hy hz hyz) (index_ne hm hz hx hzx)
  exact ⟨hne, fun e => pos_of_mul_pos_right (h e.ne') e.le,
    fun e => neg_of_mul_pos_right (h e.ne) e.le⟩

variable {ι : Type} {s : ι → Site} {d : Drawing} {adj : ι → ι → Prop} {r i j k l : ι}

/-- On a board with the scale estimates, let two distinct neighbors
of a nonroot site include its wire neighbor. Assume the port bounds
at this site and, if it is a corner, a positive turn and an exterior
wire there. Its ports admit a passage between the two coarse rays. -/
theorem across (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hs : ∀ p ∈ ports d.bound (s j), Small d.bound ⟨(s j).pos, p⟩)
    (ho : ∀ a c, (s j).other = .corner a c → 0 < tri (s j).pos a c ∧
      (tri (s j).pos a (s j).wire < 0 ∨ tri (s j).pos (s j).wire c < 0))
    (hj : j ≠ r) (hij : adj i j) (hjk : adj j k) (hik : i ≠ k)
    (hw : (s j).wire = (s i).pos ∨ (s j).wire = (s k).pos) :
    let f := fun y => coarse d.bound y - coarse d.bound (s j).pos
    Across d.bound (s j).pos (ports d.bound (s j)) (f (s i).pos) (f (s k).pos) := by
  intro f
  have hi := (h.edges _ _).mp (h.symmetric _ _ hij)
  have hk := (h.edges _ _).mp hjk
  have hne : (s i).pos ≠ (s k).pos := fun e => hik (h.different e)
  have hx : (s j).pos ≠ (0, 0) := fun e =>
    hj (h.different (e.trans (by simp only [h.start, h.origin])))
  have hd := h.distinct j
  have ht (a b : Z) (ha : a ∈ neighbors (s j)) (hb : b ∈ neighbors (s j)) (hab : a ≠ b) :
      det (f a) (f b) ≠ 0 ∧ (0 < tri (s j).pos a b → 0 < det (f a) (f b)) ∧
        (tri (s j).pos a b < 0 → det (f a) (f b) < 0) := by
    obtain ⟨u, rfl⟩ := h.listed _ _ ha
    obtain ⟨v, rfl⟩ := h.listed _ _ hb
    have hh := (List.nodup_cons.mp hd).1
    exact shifted h.large he (h.bounded j) (h.bounded u) (h.bounded v)
      (fun e => hh (e.symm ▸ ha)) hab (fun e => hh (e ▸ hb))
  cases hj' : (s j).other with
  | terminal =>
    simp [neighbors, hj'] at hi hk
    exact (hne (hi.trans hk.symm)).elim
  | bend a =>
    have ht' := (ht (s j).wire a (by simp [neighbors, hj']) (by simp [neighbors, hj'])
      (by simp [neighbors, hj'] at hd; tauto)).1
    have hb : Across d.bound (s j).pos (ports d.bound (s j)) (f (s j).wire) (f a) := by
      simp only [ports, hj'] at hs ⊢
      exact bend h.large he hx ht' hs
    simp only [neighbors, hj', List.mem_cons, List.not_mem_nil, or_false] at hi hk
    rcases hi with hi | hi <;> rcases hk with hk | hk <;> rw [hi, hk]
    · exact (hne (hi.trans hk.symm)).elim
    · exact hb
    · exact hb.symm
    · exact (hne (hi.trans hk.symm)).elim
  | corner a c =>
    have ha : a ∈ neighbors (s j) := by simp [neighbors, hj']
    have hc : c ∈ neighbors (s j) := by simp [neighbors, hj']
    have hr : (s j).wire ∈ neighbors (s j) := by simp [neighbors]
    simp [neighbors, hj'] at hd
    obtain ⟨h₁, h₂⟩ := ho a c hj'
    have ht₁ := (ht a c ha hc (by tauto)).2.1 h₁
    have ht₂ := h₂.imp (ht a (s j).wire ha hr (by grind)).2.2
      (ht (s j).wire c hr hc (by tauto)).2.2
    have ht₃ := (ht (s j).wire a hr ha (by tauto)).1
    have hb : ∀ y ∈ neighbors (s j), (s j).wire ≠ y →
        Across d.bound (s j).pos (ports d.bound (s j)) (f (s j).wire) (f y) := by
      simp only [ports, neighbors, hj'] at hs ⊢
      have hh := corner h.large he hx ht₁ ht₂ ht₃ hs
      intro y hy hy'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl | rfl
      · contradiction
      · exact hh.1
      · exact hh.2
    rcases hw with hw | hw
    · rw [← hw]
      exact hb _ hk (hw ▸ hne)
    rw [← hw]
    exact (hb _ hi (hw ▸ hne.symm)).symm

private theorem misses (ht : tri x y z ≠ 0) : Disjoint (trace (x, y)) (trace (z, z)) := by
  have he : det (y - x) x = det (y - x) y := by
    simp only [det, Prod.fst_sub, Prod.snd_sub]
    ring
  have hz : tri x y z = det (y - x) z - det (y - x) x := by
    simp only [tri_eq_det, det, Prod.fst_sub, Prod.snd_sub]
    ring
  rcases ht.lt_or_gt with h | h
  · exact (Cut.disjoint (v := y - x) (a := z) (b := z) (c := x) (d := y)
      (by unfold Cut; omega)).symm
  exact Cut.disjoint (v := y - x) (by unfold Cut; omega)

private theorem point_clear (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (trace (coarse d.bound (s i).pos, coarse d.bound (s j).pos))
      (trace (coarse d.bound (s k).pos, coarse d.bound (s k).pos)) := by
  by_cases e : i = j
  · subst j
    have hb : (d.bound : ℤ) / 2 ≤ d.bound := by omega
    have hn := coarse_ne h.large ((h.bounded i).mono hb) ((h.bounded k).mono hb)
      (fun h' => hik (h.different h'))
    simpa [trace, pt, realPt, Prod.ext_iff] using hn
  exact misses (shifted h.large he (h.bounded i) (h.bounded j) (h.bounded k)
    (h.different.ne e) (h.different.ne hjk) (h.different.ne hik.symm)).1

/-- On a board with the scale estimates and disjoint nonincident edges,
two pairs of small marks give disjoint twin segments if their sites
are equal or adjacent within each pair and distinct across pairs. -/
theorem distant (h : Board d s adj r) (he : Estimates d.bound (scale d.bound))
    (hclear : ∀ i j k l, adj i j → adj k l →
      Separate ((s i).pos, (s j).pos) ((s k).pos, (s l).pos) →
      Disjoint (trace ((s i).pos, (s j).pos)) (trace ((s k).pos, (s l).pos)))
    {a b c e : Mark} (ha : Small d.bound a) (hb : Small d.bound b)
    (hc : Small d.bound c) (hd : Small d.bound e)
    (ea : a.x = (s i).pos) (eb : b.x = (s j).pos) (ec : c.x = (s k).pos) (ed : e.x = (s l).pos)
    (hij : i = j ∨ adj i j) (hkl : k = l ∨ adj k l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) : ClearOf d.bound a b c e := by
  apply clear_of_coarse h.large ha hb hc hd
  rw [ea, eb, ec, ed]
  by_cases h₁ : i = j
  · subst j
    exact (point_clear h he hik.symm hil.symm).symm
  by_cases h₂ : k = l
  · subst l
    exact point_clear h he hik hjk
  have hr : (d.bound : ℤ) / 2 ≤ d.bound := by omega
  exact coarse_disjoint h.large ((h.bounded i).mono hr) ((h.bounded j).mono hr)
    ((h.bounded k).mono hr) ((h.bounded l).mono hr) (h.different.ne h₁)
    (hclear i j k l (hij.resolve_left h₁) (hkl.resolve_left h₂)
      ⟨h.different.ne hik, h.different.ne hil, h.different.ne hjk, h.different.ne hjl⟩)

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.StripChain
