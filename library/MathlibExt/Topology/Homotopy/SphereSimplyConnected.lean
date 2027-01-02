/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Order

import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.Subpath

/-!
# Spheres of dimension at least two are simply connected

In a real inner product space `E` of dimension at least three, finite or not, the unit sphere is
simply connected (`simplyConnectedSpace_sphere`, stated with `Module.rank`, and
`simplyConnectedSpace_sphere_of_three_le_finrank` for finite dimension). The sphere is path
connected by Mathlib's `isPathConnected_sphere`. To contract a loop, cut it into finitely many
pieces that each miss some point of the sphere, and choose a point `v` that is not an endpoint of
any piece. By stereographic projection, the sphere minus a point is homeomorphic to a vector
space, and when `E` has dimension at least three it stays path connected if `v` is removed as
well. So a piece that misses `u` can be replaced by a path with the same endpoints that misses
both `u` and `v`; this does not change the homotopy class, because the sphere minus `u` is simply
connected. The new loop misses `v`, and it can be contracted in the sphere minus that point.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Proposition A.68 (b).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Metric Topology unitInterval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two paths in the unit sphere with the same endpoints are homotopic if neither of them passes
through the point `v`: the sphere with `v` removed is simply connected, being homeomorphic by
stereographic projection to a real vector space. -/
private theorem homotopic_of_forall_ne {x y v : sphere (0 : E) 1} (γ₁ γ₂ : Path x y)
    (h₁ : ∀ s, γ₁ s ≠ v) (h₂ : ∀ s, γ₂ s ≠ v) : γ₁.Homotopic γ₂ := by
  have hv := norm_eq_of_mem_sphere v
  have : SimplyConnectedSpace ({v}ᶜ : Set (sphere (0 : E) 1)) := by
    have := (convex_univ (𝕜 := ℝ) (E := (ℝ ∙ (v : E))ᗮ)).contractibleSpace Set.univ_nonempty
    have h := (isOpenEmbedding_stereographic_symm hv).isEmbedding.isSimplyConnected_image.2
      (SimplyConnectedSpace.ofContractible Set.univ)
    rwa [Set.image_univ, range_stereographic_symm hv v.2] at h
  let lift (γ : Path x y) (h : ∀ s, γ s ≠ v) :
      Path (⟨x, γ.source ▸ h 0⟩ : ({v}ᶜ : Set (sphere (0 : E) 1))) ⟨y, γ.target ▸ h 1⟩ :=
    { toFun s := ⟨γ s, h s⟩
      source' := Subtype.ext γ.source
      target' := Subtype.ext γ.target }
  exact (SimplyConnectedSpace.paths_homotopic (lift γ₁ h₁) (lift γ₂ h₂)).map
    ⟨Subtype.val, continuous_subtype_val⟩

/-- When `E` has rank greater than two, the unit sphere of `E` stays path connected after a point
`u` and a countable set `s` are removed: stereographic projection from `u` maps what is left onto
the complement of a countable set in a real vector space of rank greater than one. -/
private theorem isPathConnected_compl_inter_compl_singleton (hE : 2 < Module.rank ℝ E)
    (u : sphere (0 : E) 1) {s : Set (sphere (0 : E) 1)} (hs : s.Countable) :
    IsPathConnected (sᶜ ∩ {u}ᶜ) := by
  have hu := norm_eq_of_mem_sphere u
  have hrank : 1 < Module.rank ℝ (ℝ ∙ (u : E))ᗮ := by
    by_contra! h
    have h2 := (Submodule.rank_add_le_rank_add_rank (ℝ ∙ (u : E)) (ℝ ∙ (u : E))ᗮ).trans
      (add_le_add (rank_span_le _) h)
    rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection, rank_top, Cardinal.mk_singleton,
      one_add_one_eq_two] at h2
    exact h2.not_gt hE
  have hφ := isOpenEmbedding_stereographic_symm hu
  have h := ((hs.preimage hφ.injective).isPathConnected_compl_of_one_lt_rank hrank).image
    hφ.continuous
  rwa [← Set.preimage_compl, Set.image_preimage_eq_inter_range,
    range_stereographic_symm hu u.2] at h

/-- When `E` has rank greater than two, a loop in the unit sphere of `E` can be deformed to the
constant loop with its base point kept fixed. -/
private theorem loop_homotopic_refl (hE : 2 < Module.rank ℝ E)
    {b : sphere (0 : E) 1} (γ : Path b b) : γ.Homotopic (Path.refl b) := by
  -- Cut the unit interval into finitely many pieces on each of which `γ` misses some point.
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun u ↦ γ ⁻¹' {u}ᶜ) (fun _ ↦ isOpen_compl_singleton.preimage γ.continuous)
    fun s _ ↦ Set.mem_iUnion.2 ⟨-γ s, ne_neg_of_mem_unit_sphere ℝ (γ s)⟩
  -- Choose a point `v` that is not an endpoint of any piece.
  obtain ⟨v, hv, -⟩ := (isPathConnected_compl_inter_compl_singleton hE b
    (Set.countable_range (γ ∘ t))).nonempty
  replace hv n : γ (t n) ≠ v := fun h ↦ hv ⟨n, h⟩
  -- Replace the pieces one after the other by paths that miss `v`.
  have key n : ∃ δ : Path (γ (t 0)) (γ (t n)),
      (∀ s, δ s ≠ v) ∧ (γ.subpath (t 0) (t n)).Homotopic δ := by
    induction n with
    | zero => exact ⟨.refl _, fun _ ↦ hv 0, by rw [Path.subpath_self]⟩
    | succ n ih =>
      obtain ⟨δ, hδ, hγδ⟩ := ih
      obtain ⟨u, hu⟩ := ht n
      have hle := htm n.le_succ
      have hγu s : γ.subpath (t n) (t (n + 1)) s ≠ u := by
        obtain ⟨r, hr, hrs⟩ := (γ.range_subpath_of_le _ _ hle).subset (Set.mem_range_self s)
        exact hrs ▸ hu hr
      obtain ⟨ε, hε⟩ := (isPathConnected_compl_inter_compl_singleton hE u
        (Set.countable_singleton v)).joinedIn _ ⟨hv n, hu ⟨le_rfl, hle⟩⟩
          _ ⟨hv (n + 1), hu ⟨hle, le_rfl⟩⟩
      refine ⟨δ.trans ε, fun s hs ↦ ?_, .trans
        (.symm ⟨Path.Homotopy.subpathTransSubpath γ _ _ _⟩)
        (hγδ.hcomp (homotopic_of_forall_ne _ _ hγu fun s ↦ (hε s).2))⟩
      obtain ⟨r, hr⟩ | ⟨r, hr⟩ := (δ.trans_range ε).subset ⟨s, hs⟩
      exacts [hδ r hr, (hε r).1 hr]
  -- The new loop misses `v`, and the sphere with `v` removed is simply connected.
  have hbv := hv 0
  have h := key N
  rw [ht0, hN N le_rfl, Path.subpath_zero_one] at h
  rw [ht0, γ.source] at hbv
  obtain ⟨δ, hδ, hγδ⟩ := h
  exact (hγδ.pathCast γ.source.symm γ.target.symm).trans
    (homotopic_of_forall_ne _ _ hδ fun _ ↦ hbv)

/-- Let `E` be a real inner product space whose dimension `Module.rank ℝ E` is greater than two,
possibly infinite. Then the unit sphere of `E` is simply connected. -/
theorem simplyConnectedSpace_sphere (hE : 2 < Module.rank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have : PathConnectedSpace (sphere (0 : E) 1) :=
    isPathConnected_iff_pathConnectedSpace.1
      (isPathConnected_sphere (Cardinal.one_lt_two.trans hE) 0 zero_le_one)
  rw [simply_connected_iff_loops_nullhomotopic]
  exact ⟨this, fun _ γ ↦ loop_homotopic_refl hE γ⟩

/-- Let `E` be a real inner product space with `3 ≤ Module.finrank ℝ E` (so `E` is
finite-dimensional of dimension at least three). Then the unit sphere of `E` is simply connected. -/
theorem simplyConnectedSpace_sphere_of_three_le_finrank (hE : 3 ≤ Module.finrank ℝ E) :
    SimplyConnectedSpace (sphere (0 : E) 1) := by
  have : Module.Finite ℝ E := Module.finite_of_finrank_pos (by omega)
  refine simplyConnectedSpace_sphere ?_
  rw [← Module.finrank_eq_rank]
  exact_mod_cast (show 2 < Module.finrank ℝ E by omega)
