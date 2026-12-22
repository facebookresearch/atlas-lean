/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for finite straightedge-and-compass constructions -/

namespace MathlibExt.Geometry.Euclidean.StraightedgeAndCompass

open Set Metric

noncomputable section

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def pt (x y : ℝ) : Plane := !₂[x, y]

private theorem pt_ne_fst {x y u v : ℝ} (h : x ≠ u) : pt x y ≠ pt u v :=
  fun he ↦ h (congrArg (fun p : Plane ↦ p 0) he)

private theorem pt_ne_snd {x y u v : ℝ} (h : y ≠ v) : pt x y ≠ pt u v :=
  fun he ↦ h (congrArg (fun p : Plane ↦ p 1) he)

private theorem eq_pt_of_coords {p : Plane} {x y : ℝ} (hx : p 0 = x) (hy : p 1 = y) :
    p = pt x y := by
  ext i
  fin_cases i <;> assumption

private theorem dist_sq (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  simp [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs]

private theorem mem_unit_circle (p : Plane) (x y : ℝ) :
    p ∈ sphere (pt x y) 1 ↔ (p 0 - x) ^ 2 + (p 1 - y) ^ 2 = 1 := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 1), dist_sq, one_pow]
  rfl

private theorem unit_radius (x y u v : ℝ) (h : (x - u) ^ 2 + (y - v) ^ 2 = 1) :
    dist (pt x y) (pt u v) = 1 := (mem_unit_circle (pt x y) u v).2 h

private def height : ℝ := Real.sqrt 3 / 2

-- Compute the exact intersection directly from the two distance equations.
private theorem unit_circle_inter : sphere (pt 0 0) 1 ∩ sphere (pt 1 0) 1 =
    {pt (1 / 2) height, pt (1 / 2) (-height)} := by
  have hs : height ^ 2 = 3 / 4 := by
    rw [height, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext p
  simp only [mem_inter_iff, mem_unit_circle, sub_zero, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨h₀, h₁⟩
    have hp0 : p 0 = 1 / 2 := by nlinarith
    rw [hp0] at h₀
    have hp1 : p 1 ^ 2 = height ^ 2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hp1 with hl | hr
    · exact Or.inl (eq_pt_of_coords hp0 hl)
    · exact Or.inr (eq_pt_of_coords hp0 hr)
  · rintro (rfl | rfl) <;>
      change (_ : ℝ) ^ 2 + _ = 1 ∧ ((_ : ℝ) - 1) ^ 2 + _ = 1 <;>
      norm_num [pt, hs, neg_sq]

private abbrev horizontal : Set Plane := line[ℝ, pt 0 0, pt 2 0]
private abbrev vertical : Set Plane := line[ℝ, pt 1 (-1), pt 1 1]

private theorem mem_horizontal (p : Plane) : p ∈ horizontal ↔ p 1 = 0 := by
  change p ∈ line[ℝ, pt 0 0, pt 2 0] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    norm_num [AffineMap.lineMap_apply, pt, vsub_eq_sub, vadd_eq_add]
  · intro h
    refine ⟨p 0 / 2, ?_⟩
    ext i
    fin_cases i <;> norm_num [AffineMap.lineMap_apply, pt, vsub_eq_sub, vadd_eq_add, h]

private theorem mem_vertical (p : Plane) : p ∈ vertical ↔ p 0 = 1 := by
  change p ∈ line[ℝ, pt 1 (-1), pt 1 1] ↔ _
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    norm_num [AffineMap.lineMap_apply, pt, vsub_eq_sub, vadd_eq_add]
  · intro h
    refine ⟨(p 1 + 1) / 2, ?_⟩
    ext i
    fin_cases i <;> norm_num [AffineMap.lineMap_apply, pt, vsub_eq_sub, vadd_eq_add, h]

-- A line–line intersection and a line–circle tangency, computed independently of reachability.
private theorem lines_inter : horizontal ∩ vertical = {pt 1 0} := by
  ext p
  simp only [mem_inter_iff, mem_horizontal, mem_vertical, mem_singleton_iff]
  exact ⟨fun ⟨hy, hx⟩ ↦ eq_pt_of_coords hx hy, fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

private theorem tangent_inter : vertical ∩ sphere (pt 0 0) 1 = {pt 1 0} := by
  ext p
  simp only [mem_inter_iff, mem_vertical, mem_unit_circle, sub_zero, mem_singleton_iff]
  constructor
  · rintro ⟨hx, h⟩
    rw [hx] at h
    exact eq_pt_of_coords hx (by nlinarith)
  · rintro rfl
    change (1 : ℝ) = 1 ∧ (1 : ℝ) ^ 2 + 0 ^ 2 = 1
    norm_num

private theorem horizontal_infinite : horizontal.Infinite := by
  have hi := AffineMap.lineMap_injective ℝ (pt_ne_fst (y := 0) (v := 0) (by norm_num : (0:ℝ) ≠ 2))
  exact (infinite_range_of_injective hi).mono (by
    rintro _ ⟨t, rfl⟩
    exact AffineMap.lineMap_mem_affineSpan_pair t _ _)

-- The midpoint is on the only drawn line and is not a seed point. The construction's actual
-- mark guard rejects it. Mere membership in the intersection of the line with itself would not.
example : pt 1 0 ∈ horizontal ∧ pt 1 0 ∉ ({pt 0 0, pt 2 0} : Set Plane) ∧
    ¬ Markable {horizontal} (pt 1 0) := by
  refine ⟨(mem_horizontal _).2 rfl, ?_, ?_⟩
  · simp [pt_ne_fst (by norm_num : (1 : ℝ) ≠ 0), pt_ne_fst (by norm_num : (1 : ℝ) ≠ 2)]
  · exact fun h ↦ horizontal_infinite.not_finite (markable_singleton_iff.mp h).1

private def unitSeed : Finset Plane := by
  classical
  exact {pt 0 0, pt 1 0}

private theorem unit_ne : pt 0 0 ≠ pt 1 0 := pt_ne_fst (by norm_num)

private theorem unitSeed_card : 2 ≤ unitSeed.card := by
  classical
  simp [unitSeed, unit_ne]

-- The seed is included at time zero. Both points of the exact two-point intersection are allowed.
example : pt 0 0 ∈ constructiblePoints unitSeed unitSeed_card := by
  classical
  exact mem_constructiblePoints_of_mem (by simp [unitSeed])

example : ({pt (1 / 2) height, pt (1 / 2) (-height)} : Set Plane) ⊆
    constructiblePoints unitSeed unitSeed_card := by
  classical
  have h₀ : pt 0 0 ∈ constructiblePoints unitSeed unitSeed_card :=
    mem_constructiblePoints_of_mem (by simp [unitSeed])
  have h₁ : pt 1 0 ∈ constructiblePoints unitSeed unitSeed_card :=
    mem_constructiblePoints_of_mem (by simp [unitSeed])
  have hd : dist (pt 0 0) (pt 1 0) = 1 := unit_radius 0 0 1 0 (by norm_num)
  have he : dist (pt 1 0) (pt 0 0) = 1 := (dist_comm ..).trans hd
  have hi : sphere (pt 0 0) (dist (pt 0 0) (pt 1 0)) ∩
      sphere (pt 1 0) (dist (pt 1 0) (pt 0 0)) =
      {pt (1 / 2) height, pt (1 / 2) (-height)} := by simpa [hd, he] using unit_circle_inter
  intro p hp
  exact mem_constructiblePoints_of_circle_inter_circle h₀ h₁ h₁ h₀ unit_ne unit_ne.symm
    (hi.symm ▸ (finite_singleton _).insert _) (hi.symm ▸ hp)

-- If another seed can already construct the two normalized points, every construction from
-- the normalized seed can be replayed from that seed. Use only the public closure rules.
example {U : Finset Plane} (hU : 2 ≤ U.card)
    (h₀ : pt 0 0 ∈ constructiblePoints U hU) (h₁ : pt 1 0 ∈ constructiblePoints U hU) :
    constructiblePoints unitSeed unitSeed_card ⊆ constructiblePoints U hU := by
  classical
  apply constructiblePoints_subset
  · intro p hp
    have h : p = pt 0 0 ∨ p = pt 1 0 := by simpa [unitSeed] using hp
    rcases h with rfl | rfl
    · exact h₀
    · exact h₁
  · exact fun {_ _ _ _ _} ↦ mem_constructiblePoints_of_line_inter_line
  · exact fun {_ _ _ _ _} ↦ mem_constructiblePoints_of_line_inter_circle
  · exact fun {_ _ _ _ _} ↦ mem_constructiblePoints_of_circle_inter_circle

private def lineSeed : Finset Plane := by
  classical
  exact {pt 0 0, pt 2 0, pt 1 (-1), pt 1 1, pt (-1) 0}

private theorem lineSeed_card : 2 ≤ lineSeed.card := by
  classical
  exact Finset.one_lt_card.mpr
    ⟨pt 0 0, by simp [lineSeed], pt 2 0, by simp [lineSeed], pt_ne_fst (by norm_num)⟩

-- Find a new point by line–line intersection, and independently by a tangent line and circle.
example : pt 1 0 ∈ constructiblePoints lineSeed lineSeed_card := by
  classical
  apply mem_constructiblePoints_of_line_inter_line
    (a := pt 0 0) (b := pt 2 0) (c := pt 1 (-1)) (d := pt 1 1)
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact pt_ne_fst (by norm_num)
  · exact pt_ne_snd (by norm_num)
  · rw [lines_inter]
    exact finite_singleton _
  · rw [lines_inter]
    exact mem_singleton _

example : pt 1 0 ∈ constructiblePoints lineSeed lineSeed_card := by
  classical
  have hd : dist (pt 0 0) (pt (-1) 0) = 1 := unit_radius 0 0 (-1) 0 (by norm_num)
  apply mem_constructiblePoints_of_line_inter_circle
    (a := pt 1 (-1)) (b := pt 1 1) (c := pt 0 0) (d := pt (-1) 0)
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact mem_constructiblePoints_of_mem (by simp [lineSeed])
  · exact pt_ne_snd (by norm_num)
  · exact pt_ne_fst (by norm_num)
  · rw [hd, tangent_inter]
    exact mem_singleton _

end

end MathlibExt.Geometry.Euclidean.StraightedgeAndCompass
