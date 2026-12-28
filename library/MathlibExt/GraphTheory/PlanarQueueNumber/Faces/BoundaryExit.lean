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

public import MathlibExt.GraphTheory.PlanarQueueNumber.Faces.Barycentric

/-! # Leaving a triangle through a side -/

@[expose] public section

namespace PlanarQueueNumber.Geometry.Faces

open Set

/-- **First exit from a triangle.** A segment from the interior of a nondegenerate triangle to a
noninterior point first reaches a point of the closed triangle with a zero barycentric coordinate.
-/
public theorem segment_exit_from_interior {a b c p q : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hp : p ∈ interior (convexHull ℝ {a, b, c}))
    (hq : q ∉ interior (convexHull ℝ {a, b, c})) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      (∀ s : ℝ, 0 ≤ s → s < t → (1 - s) • p + s • q ∈ interior (convexHull ℝ {a, b, c})) ∧
      let z := (1 - t) • p + t • q
      z ∈ convexHull ℝ {a, b, c} ∧
        (bary1 a b c z = 0 ∨ bary2 a b c z = 0 ∨ bary3 a b c z = 0) := by
  have ⟨hp1, hp2, hp3⟩ := (mem_triangle_iff_bary h).2.mp hp
  have hqn : ¬ (0 < bary1 a b c q ∧ 0 < bary2 a b c q ∧ 0 < bary3 a b c q) := fun hh =>
    hq ((mem_triangle_iff_bary h).2.mpr hh)
  let r (f : ℝ × ℝ → ℝ) : ℝ := if f q ≤ 0 then f p / (f p - f q) else 2
  have hr_pos : ∀ f : ℝ × ℝ → ℝ, 0 < f p → 0 < r f := by
    intro f hfp
    dsimp only [r]
    split_ifs with hfq
    · exact div_pos hfp (by linarith)
    · norm_num
  have hr_le : ∀ f : ℝ × ℝ → ℝ, 0 < f p → f q ≤ 0 → r f ≤ 1 := by
    intro f hfp hfq
    simp only [r, hfq, ite_true]
    exact (div_le_one (by linarith)).mpr (by linarith)
  have hr_eval : ∀ (f : ℝ × ℝ → ℝ) (t : ℝ), 0 < f p → 0 ≤ t → t ≤ 1 → t ≤ r f →
      0 ≤ (1 - t) * f p + t * f q := by
    intro f t hfp ht0 ht1 htr
    dsimp only [r] at htr
    split_ifs at htr with hfq
    · have hden : 0 < f p - f q := by linarith
      have hmul : t * (f p - f q) ≤ f p := (le_div_iff₀ hden).mp htr
      linarith
    · push Not at hfq
      nlinarith
  have hr_strict : ∀ (f : ℝ × ℝ → ℝ) (t : ℝ), 0 < f p → 0 ≤ t → t ≤ 1 → t < r f →
      0 < (1 - t) * f p + t * f q := by
    intro f t hfp ht0 ht1 htr
    dsimp only [r] at htr
    split_ifs at htr with hfq
    · have hden : 0 < f p - f q := by linarith
      have hmul : t * (f p - f q) < f p := (lt_div_iff₀ hden).mp htr
      linarith
    · push Not at hfq
      rcases eq_or_lt_of_le ht0 with rfl | ht0'
      · linarith
      · nlinarith
  have hr_zero : ∀ f : ℝ × ℝ → ℝ, 0 < f p → f q ≤ 0 →
      (1 - r f) * f p + r f * f q = 0 := by
    intro f hfp hfq
    simp only [r, hfq, ite_true]
    have hden : f p - f q ≠ 0 := by linarith
    field_simp [hden]; ring
  let t1 := r (bary1 a b c)
  let t2 := r (bary2 a b c)
  let t3 := r (bary3 a b c)
  let t := min t1 (min t2 t3)
  have ht0 : 0 < t := lt_min (hr_pos _ hp1) (lt_min (hr_pos _ hp2) (hr_pos _ hp3))
  have ht1 : t ≤ 1 := by
    by_cases h1 : bary1 a b c q ≤ 0
    · exact (min_le_left _ _).trans (hr_le _ hp1 h1)
    by_cases h2 : bary2 a b c q ≤ 0
    · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (hr_le _ hp2 h2)
    by_cases h3 : bary3 a b c q ≤ 0
    · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (hr_le _ hp3 h3)
    push Not at h1 h2 h3
    exact (hqn ⟨h1, h2, h3⟩).elim
  refine ⟨t, ht0, ht1, fun s hs0 hst => ?_, ?_, ?_⟩
  · rw [(mem_triangle_iff_bary h).2]
    have hsum : (1 - s) + s = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    exact ⟨hr_strict _ s hp1 hs0 (by linarith) (lt_of_lt_of_le hst (min_le_left _ _)),
      hr_strict _ s hp2 hs0 (by linarith)
        (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_left _ _))),
      hr_strict _ s hp3 hs0 (by linarith)
        (lt_of_lt_of_le hst ((min_le_right _ _).trans (min_le_right _ _)))⟩
  · rw [(mem_triangle_iff_bary h).1]
    have hsum : (1 - t) + t = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    have ht0' : 0 ≤ t := ht0.le
    exact ⟨hr_eval _ t hp1 ht0' ht1 (min_le_left _ _),
      hr_eval _ t hp2 ht0' ht1 ((min_le_right _ _).trans (min_le_left _ _)),
      hr_eval _ t hp3 ht0' ht1 ((min_le_right _ _).trans (min_le_right _ _))⟩
  · have hsum : (1 - t) + t = 1 := by ring
    rw [bary1_affine hsum, bary2_affine hsum, bary3_affine hsum]
    have hmin : t = t1 ∨ t = t2 ∨ t = t3 := by
      rcases min_choice t1 (min t2 t3) with h' | h'
      · exact Or.inl h'
      · rcases min_choice t2 t3 with h'' | h''
        · exact Or.inr (Or.inl (h'.trans h''))
        · exact Or.inr (Or.inr (h'.trans h''))
    rcases hmin with heq | heq | heq
    · have hle1 : t1 ≤ 1 := heq ▸ ht1
      have hq1 : bary1 a b c q ≤ 0 := by
        by_contra hpos; simp only [t1, r, hpos, ite_false] at hle1; linarith
      exact Or.inl (heq ▸ hr_zero _ hp1 hq1)
    · have hle2 : t2 ≤ 1 := heq ▸ ht1
      have hq2 : bary2 a b c q ≤ 0 := by
        by_contra hpos; simp only [t2, r, hpos, ite_false] at hle2; linarith
      exact Or.inr (Or.inl (heq ▸ hr_zero _ hp2 hq2))
    · have hle3 : t3 ≤ 1 := heq ▸ ht1
      have hq3 : bary3 a b c q ≤ 0 := by
        by_contra hpos; simp only [t3, r, hpos, ite_false] at hle3; linarith
      exact Or.inr (Or.inr (heq ▸ hr_zero _ hp3 hq3))

-- A point in a closed triangle with one vanishing barycentric coordinate lies on the opposite edge.
-- In a nondegenerate triangle a closed-hull point with a zero barycentric coordinate lies on the
-- opposite side.
public theorem mem_edge_of_bary_zero {a b c z : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hz : z ∈ convexHull ℝ {a, b, c}) :
    (bary1 a b c z = 0 → z ∈ segment ℝ b c) ∧
    (bary2 a b c z = 0 → z ∈ segment ℝ a c) ∧
    (bary3 a b c z = 0 → z ∈ segment ℝ a b) := by
  have ⟨h1, h2, h3⟩ := (mem_triangle_iff_bary h).1.mp hz
  have hsum := bary_sum h z
  have hcomb := bary_comb h z
  refine ⟨fun hz1 => ?_, fun hz2 => ?_, fun hz3 => ?_⟩
  · refine ⟨bary2 a b c z, bary3 a b c z, h2, h3, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz1, zero_smul, zero_add]
  · refine ⟨bary1 a b c z, bary3 a b c z, h1, h3, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz2, zero_smul, add_zero]
  · refine ⟨bary1 a b c z, bary2 a b c z, h1, h2, by linarith, ?_⟩
    conv_rhs => rw [← hcomb]
    rw [hz3, zero_smul, add_zero]

-- Boundary exit along a segment starting on open edge `ac` and heading into the `b`-side.
/-- **Exit through a different side.** A segment entering a nondegenerate triangle from the open
side opposite the second vertex and ending outside its interior on the positive side meets one of
the other two sides. -/
public theorem segment_exit_from_ac_edge {a b c p q : ℝ × ℝ} (h : cross (b - a) (c - a) ≠ 0)
    (hp1 : 0 < bary1 a b c p) (hp2 : bary2 a b c p = 0) (hp3 : 0 < bary3 a b c p)
    (hq2 : 0 < bary2 a b c q) (hqout : q ∉ interior (convexHull ℝ {a, b, c})) :
    ∃ z ∈ segment ℝ p q, 0 < bary2 a b c z ∧ (z ∈ segment ℝ a b ∨ z ∈ segment ℝ b c) := by
  have hqn : ¬ (0 < bary1 a b c q ∧ 0 < bary2 a b c q ∧ 0 < bary3 a b c q) := fun hh =>
    hqout ((mem_triangle_iff_bary h).2.mpr hh)
  have h13 : bary1 a b c q ≤ 0 ∨ bary3 a b c q ≤ 0 := by
    by_contra hboth
    push Not at hboth
    exact hqn ⟨hboth.1, hq2, hboth.2⟩
  let r1 := if bary1 a b c q ≤ 0 then bary1 a b c p / (bary1 a b c p - bary1 a b c q) else 2
  let r3 := if bary3 a b c q ≤ 0 then bary3 a b c p / (bary3 a b c p - bary3 a b c q) else 2
  let t := min r1 r3
  have ht0 : 0 < t := by
    apply lt_min
    · dsimp only [r1]; split_ifs with h1
      · exact div_pos hp1 (by linarith)
      · norm_num
    · dsimp only [r3]; split_ifs with h3
      · exact div_pos hp3 (by linarith)
      · norm_num
  have ht1 : t ≤ 1 := by
    rcases h13 with h1 | h3
    · refine (min_le_left _ _).trans ?_
      simp only [r1, h1, ite_true]
      exact (div_le_one (by linarith)).mpr (by linarith)
    · refine (min_le_right _ _).trans ?_
      simp only [r3, h3, ite_true]
      exact (div_le_one (by linarith)).mpr (by linarith)
  let z := (1 - t) • p + t • q
  have hsum : (1 - t) + t = 1 := by ring
  have hzmem : z ∈ segment ℝ p q := ⟨1 - t, t, by linarith, ht0.le, hsum, rfl⟩
  have hz2 : 0 < bary2 a b c z := by
    dsimp only [z]
    rw [bary2_affine hsum, hp2, mul_zero, zero_add]
    exact mul_pos ht0 hq2
  have hz1 : 0 ≤ bary1 a b c z := by
    dsimp only [z]; rw [bary1_affine hsum]
    have htr : t ≤ r1 := min_le_left _ _
    dsimp only [r1] at htr
    split_ifs at htr with h1
    · have hle := (le_div_iff₀ (by linarith : 0 < bary1 a b c p - bary1 a b c q)).mp htr; linarith
    · push Not at h1; nlinarith
  have hz3 : 0 ≤ bary3 a b c z := by
    dsimp only [z]; rw [bary3_affine hsum]
    have htr : t ≤ r3 := min_le_right _ _
    dsimp only [r3] at htr
    split_ifs at htr with h3
    · have hle := (le_div_iff₀ (by linarith : 0 < bary3 a b c p - bary3 a b c q)).mp htr; linarith
    · push Not at h3; nlinarith
  have hztri : z ∈ convexHull ℝ {a, b, c} := (mem_triangle_iff_bary h).1.mpr ⟨hz1, hz2.le, hz3⟩
  refine ⟨z, hzmem, hz2, ?_⟩
  rcases min_choice r1 r3 with heq | heq
  · have hle : r1 ≤ 1 := heq ▸ ht1
    have hq1 : bary1 a b c q ≤ 0 := by
      by_contra hpos; simp only [r1, hpos, ite_false] at hle; linarith
    have hz10 : bary1 a b c z = 0 := by
      dsimp only [z, t]; rw [bary1_affine (by ring), heq]
      simp only [r1, hq1, ite_true]
      have hden : bary1 a b c p - bary1 a b c q ≠ 0 := by linarith
      field_simp [hden]; ring
    exact Or.inr ((mem_edge_of_bary_zero h hztri).1 hz10)
  · have hle : r3 ≤ 1 := heq ▸ ht1
    have hq3 : bary3 a b c q ≤ 0 := by
      by_contra hpos; simp only [r3, hpos, ite_false] at hle; linarith
    have hz30 : bary3 a b c z = 0 := by
      dsimp only [z, t]; rw [bary3_affine (by ring), heq]
      simp only [r3, hq3, ite_true]
      have hden : bary3 a b c p - bary3 a b c q ≠ 0 := by linarith
      field_simp [hden]; ring
    exact Or.inl ((mem_edge_of_bary_zero h hztri).2.2 hz30)

end PlanarQueueNumber.Geometry.Faces
