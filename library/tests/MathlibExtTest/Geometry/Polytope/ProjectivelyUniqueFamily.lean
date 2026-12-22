/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Polytope.ProjectivelyUniqueFamily

public section

open MathlibExt.Geometry.ProjectivelyUniquePolytopesOWR11136Problem019Wanted
open MathlibExt.Geometry.Polytope.ProjectiveRigidity

namespace MathlibExtTest.Geometry.Polytope.ProjectivelyUniqueFamily

/-- The homogeneous convention recovers the input from the identity matrix. -/
theorem identity_projection {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : projMap 1 x = x := by
  ext i
  simp [projMap, homog]

/-- Zero and strictly positive entries have distinct roles; negative entries are unrestricted. -/
theorem tracks_boundaries : Tracks (-1) 1 ∧ ¬Tracks 0 1 ∧ ¬Tracks 1 0 := by
  norm_num [Tracks]

/-- Every configuration preserves its own rows, including ties at negative values. -/
theorem preservesRows_refl {A I J : Type} [Fintype I] (a : A → I → ℝ) (q : J → Bool → I → ℝ) :
    PreservesRows a a q q := by
  exact ⟨fun _ _ => ⟨id, id⟩, fun _ _ _ => ⟨id, id⟩,
    fun p _ => ⟨p, fun _ => ⟨id, id⟩, fun _ => ⟨id, id⟩, fun _ => id⟩⟩

/-- Keeping every entry positive does not suffice if a tie in a pair is destroyed. -/
theorem broken_tie : ¬PreservesRows (fun _ : Unit => (1 : Unit → ℝ)) (fun _ => 1)
    (fun (_ : Unit) _ => 1) (fun _ b _ => if b then 1 else 2) := by
  intro h
  obtain ⟨r, hr, _, he⟩ := h.2.2 1 (by simp [dotProduct])
  have ht := he () rfl
  simp [dotProduct] at ht
  linarith [(hr ()).2 one_pos]

/-- Already the first two members of the family cannot be combinatorially equivalent. -/
theorem first_two_distinct :
    ∃ V W : Finset (EuclideanSpace ℝ (Fin 29)),
      IsPolytopeVertexSet V ∧ IsProjectivelyUnique V ∧ V.card = 48 ∧
      IsPolytopeVertexSet W ∧ IsProjectivelyUnique W ∧ W.card = 50 ∧
      ∀ f, ¬ IsCombinatorialEquivalence f V W := by
  obtain ⟨V, hv, hu, hc⟩ := exists_projectivelyUnique_dim29 0
  obtain ⟨W, hw, ht, hd⟩ := exists_projectivelyUnique_dim29 1
  refine ⟨V, W, hv, hu, hc, hw, ht, hd, fun f hf => ?_⟩
  have : V.card = W.card := by simpa using hf.1.ncard_eq
  omega

end MathlibExtTest.Geometry.Polytope.ProjectivelyUniqueFamily
