/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.Euclidean.AffineIsometryGroup
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Tests for the topological group of Euclidean isometries

These examples check the topological-group and separation instances on the isometry group of an
arbitrary (possibly infinite-dimensional) real normed space, the agreement of its topology with
the compact-open topology, and, on the Euclidean plane, local compactness, the description by
translation and linear parts, compactness of the set of isometries moving a point by a bounded
amount, and both directions of the discreteness criterion, including a finite group with a
nontrivial stabilizer.
-/

@[expose] public section

open Filter Topology Metric

namespace MathlibExtTest.Geometry.Euclidean.AffineIsometryGroup

local notation "E²" => EuclideanSpace ℝ (Fin 2)

-- In any real normed space, for instance `ℓ²`, the isometry group is a Hausdorff topological
-- group acting continuously on the space.
example : IsTopologicalGroup (lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵃⁱ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
    T2Space (lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵃⁱ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) ∧
    ContinuousSMul (lp (fun _ : ℕ ↦ ℝ) 2 ≃ᵃⁱ[ℝ] lp (fun _ : ℕ ↦ ℝ) 2) (lp (fun _ : ℕ ↦ ℝ) 2) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

-- The topology is that of pointwise convergence, and also the compact-open topology.
example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Topology.IsInducing (fun f : E ≃ᵃⁱ[ℝ] E ↦ (f : E → E)) ∧
      Topology.IsInducing (AffineIsometryEquiv.toContinuousMap : (E ≃ᵃⁱ[ℝ] E) → C(E, E)) :=
  ⟨AffineIsometryEquiv.isInducing_coeFn, AffineIsometryEquiv.isInducing_toContinuousMap⟩

example (u : ℕ → E² ≃ᵃⁱ[ℝ] E²) (f : E² ≃ᵃⁱ[ℝ] E²)
    (h : ∀ x, Tendsto (fun n ↦ u n x) atTop (𝓝 (f x))) : Tendsto u atTop (𝓝 f) :=
  AffineIsometryEquiv.tendsto_nhds_iff.2 h

example : LocallyCompactSpace (E² ≃ᵃⁱ[ℝ] E²) := inferInstance

-- An isometry of the plane is given by a translation part and a norm-preserving linear part.
example (v : E²) (A : E² →L[ℝ] E²) (hA : ∀ x, ‖A x‖ = ‖x‖) :
    ∃ f : E² ≃ᵃⁱ[ℝ] E², AffineIsometryEquiv.toTranslationLinear f = (v, A) := by
  have h : (v, A) ∈ Set.range AffineIsometryEquiv.toTranslationLinear := by
    rw [AffineIsometryEquiv.range_toTranslationLinear]
    exact ⟨Set.mem_univ _, hA⟩
  exact h

-- The isometries moving the origin by at most `1` form a compact set.
example : IsCompact {f : E² ≃ᵃⁱ[ℝ] E² | dist (f 0) 0 ≤ 1} :=
  AffineIsometryEquiv.isCompact_setOf_dist_le 0 1

-- A finite group of isometries is discrete, hence acts properly discontinuously.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [Finite Γ] : ProperlyDiscontinuousSMul Γ E² :=
  (AffineIsometryEquiv.discreteTopology_iff_properlyDiscontinuousSMul Γ).1 inferInstance

-- Both directions of the discreteness criterion.
example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²)) [DiscreteTopology Γ] (x : E²) :
    {f | f ∈ Γ ∧ dist (f x) x ≤ 10}.Finite :=
  (AffineIsometryEquiv.discreteTopology_iff_finite_dist_le Γ).1 inferInstance x 10

example (Γ : Subgroup (E² ≃ᵃⁱ[ℝ] E²))
    (h : ∀ (x : E²) (r : ℝ), {f | f ∈ Γ ∧ dist (f x) x ≤ r}.Finite) : DiscreteTopology Γ :=
  (AffineIsometryEquiv.discreteTopology_iff_finite_dist_le Γ).2 h

-- A nontrivial stabilizer: the half-turn `x ↦ -x` generates a finite group, which acts properly
-- discontinuously, and both of its elements fix the origin. So the elements of the group moving
-- the origin by at most `0` are `1` and the half-turn, two distinct elements, although the orbit
-- of the origin is a single point: the criterion counts group elements, not orbit points.
example : let σ : E² ≃ᵃⁱ[ℝ] E² := (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv
    Finite (Subgroup.zpowers σ) ∧ ProperlyDiscontinuousSMul (Subgroup.zpowers σ) E² ∧
      σ ≠ 1 ∧ (∀ f ∈ Subgroup.zpowers σ, f 0 = 0) ∧
      MulAction.orbit (Subgroup.zpowers σ) (0 : E²) = {0} ∧
      {1, σ} ⊆ {f | f ∈ Subgroup.zpowers σ ∧ dist (f 0) 0 ≤ 0} := by
  intro σ
  have hfin : Finite (Subgroup.zpowers σ) :=
    finite_zpowers.mpr (isOfFinOrder_iff_pow_eq_one.2 ⟨2, by norm_num, by
      rw [pow_two]; ext x; simp [σ]⟩)
  have hfix : ∀ f ∈ Subgroup.zpowers σ, f 0 = 0 := by
    have : Subgroup.zpowers σ ≤ MulAction.stabilizer (E² ≃ᵃⁱ[ℝ] E²) (0 : E²) :=
      (Subgroup.zpowers_le).2 (by
        simp [MulAction.mem_stabilizer_iff, AffineIsometryEquiv.smul_def, σ])
    exact fun f hf ↦ by
      simpa [MulAction.mem_stabilizer_iff, AffineIsometryEquiv.smul_def] using this hf
  refine ⟨hfin, (AffineIsometryEquiv.discreteTopology_iff_properlyDiscontinuousSMul _).1
    inferInstance, fun h ↦ ?_, hfix, ?_, ?_⟩
  · have := congrArg (fun f : E² ≃ᵃⁱ[ℝ] E² ↦ f (EuclideanSpace.single 0 1) 0) h
    norm_num [σ] at this
  · ext x
    simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨g, rfl⟩
      exact hfix g g.2
    · rintro rfl
      exact ⟨1, one_smul _ _⟩
  · rintro f (rfl | rfl)
    · exact ⟨Subgroup.one_mem _, by simp⟩
    · exact ⟨Subgroup.mem_zpowers σ, by simp [hfix σ (Subgroup.mem_zpowers σ)]⟩

-- Isometries act on the plane by evaluation, isometrically.
example (f : E² ≃ᵃⁱ[ℝ] E²) (x y : E²) : f • x = f x ∧ dist (f • x) (f • y) = dist x y :=
  ⟨rfl, dist_smul f x y⟩

end MathlibExtTest.Geometry.Euclidean.AffineIsometryGroup
