/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Convex.ConeComplementCenters

open ConeComplementCenters Set Complex

-- For the zero cone on the real line the complement is nonempty but has no star centre.
example (x : ℝ) : ¬StarConvex ℝ x (((⊥ : PointedCone ℝ ℝ) : Set ℝ)ᶜ) := by
  have hn : (((⊥ : PointedCone ℝ ℝ) : Set ℝ)ᶜ).Nonempty := ⟨1, by simp⟩
  intro h
  obtain ⟨hout, hin⟩ := (starConvex_compl_cone_iff _ hn _).mp h
  simp at hin hout
  exact hout hin

-- The whole-space exception really is exceptional: its empty complement is star-convex
-- even at a point inside the cone. For a proper half-ray, a negative centre works instead.
example : StarConvex ℝ (1 : ℝ) (((⊤ : PointedCone ℝ ℝ) : Set ℝ)ᶜ) := by simp [starConvex_empty]

example : StarConvex ℝ (-2 : ℝ) (((ℝ ∙₊ (1 : ℝ) : PointedCone ℝ ℝ) : Set ℝ)ᶜ) := by
  let C := (ℝ ∙₊ (1 : ℝ) : PointedCone ℝ ℝ)
  have hneg : (-2 : ℝ) ∉ C := by
    rw [PointedCone.mem_hull_singleton]; rintro ⟨r, hr, he⟩; simp at he; linarith
  apply (starConvex_compl_cone_iff C ⟨-2, hneg⟩ _).mpr
  exact ⟨hneg, PointedCone.mem_hull_singleton.mpr ⟨2, by norm_num, by norm_num⟩⟩

-- An oblique ray: a positive multiple of its generating direction is a centre; a transverse
-- point is not, even though it also lies outside the deleted ray.
example : let u : ℝ × ℝ := (1, 1)
    let S := ((ℝ ∙₊ (-u) : PointedCone ℝ (ℝ × ℝ)) : Set (ℝ × ℝ))ᶜ
    StarConvex ℝ (2, 2) S ∧ ¬StarConvex ℝ (1, 0) S := by
  let u : ℝ × ℝ := (1, 1)
  have hn : u ≠ 0 := by simp [u, Prod.ext_iff]
  refine ⟨(starConvex_compl_ray_iff hn _).mpr ⟨2, by norm_num, by norm_num [u, Prod.ext_iff]⟩, ?_⟩
  intro h
  obtain ⟨r, hr, he⟩ := (starConvex_compl_ray_iff hn _).mp h
  have he' := congrArg Prod.snd he
  simp [u] at he'; linarith

-- The point i lies in the open domain, but the midpoint of its segment to −i is the removed tip.
example : I ∈ slitPlane ∧ ¬StarConvex ℝ I slitPlane ∧ StarConvex ℝ (3 : ℂ) slitPlane := by
  obtain ⟨-, -, -, h⟩ := slitPlane_star_centers
  refine ⟨by simp [mem_slitPlane_iff], fun bad => ?_, (h _).mpr (by norm_num)⟩
  simpa using ((h I).mp bad).1
