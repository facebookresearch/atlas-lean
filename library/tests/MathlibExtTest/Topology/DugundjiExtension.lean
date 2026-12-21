/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.DugundjiExtension
import Mathlib.LinearAlgebra.Finsupp.Pi

/-!
# Boundary cases for Dugundji extension
-/

open Set

-- A target interval may be open: both strict endpoints are preserved by the same extension.
example {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {s : Set X}
    (hs : IsClosed s) (hne : s.Nonempty) (f : C(s, ℝ)) (hf : ∀ a, f a ∈ Ioo 0 1) :
    ∃ g : C(X, ℝ), (∀ a : s, g a = f a) ∧ ∀ x, g x ∈ Ioo 0 1 := by
  obtain ⟨g, hg, hr⟩ := f.exists_extension_range_subset_convexHull hs hne
  refine ⟨g, fun a ↦ DFunLike.congr_fun hg a, fun x ↦ ?_⟩
  exact convexHull_min (range_subset_iff.mpr hf) (convex_Ioo 0 1) (hr (mem_range_self x))

-- Finite support is preserved in the ambient product topology. Closing the hull would not
-- establish this: finite truncations of the constant-one sequence converge to it pointwise.
example {X : Type*} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] {s : Set X}
    (hs : IsClosed s) (hne : s.Nonempty) (f : C(s, ℕ → ℝ))
    (hf : ∀ a, ∃ v : ℕ →₀ ℝ, (v : ℕ → ℝ) = f a) :
    ∃ g : C(X, ℕ → ℝ), g.restrict s = f ∧ ∀ x, ∃ v : ℕ →₀ ℝ, (v : ℕ → ℝ) = g x := by
  obtain ⟨g, hg, hr⟩ := f.exists_extension_range_subset_convexHull hs hne
  let L : (ℕ →₀ ℝ) →ₗ[ℝ] (ℕ → ℝ) := Finsupp.lcoeFun
  have hsub : range f ⊆ (LinearMap.range L : Set (ℕ → ℝ)) := range_subset_iff.mpr hf
  exact ⟨g, hg, fun x ↦ convexHull_min hsub (LinearMap.range L).convex (hr (mem_range_self x))⟩

-- The indiscrete topology on an arbitrary real vector space is locally convex, even though
-- it is not Hausdorff when the space has two distinct vectors.
example {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IndiscreteTopology E]
    (v w : E) (f : C(↥({(0 : ℝ), 1} : Set ℝ), E)) (hf : ∀ a, f a = v ∨ f a = w) :
    ∃ g : C(ℝ, E), g.restrict _ = f ∧ ∀ x, g x ∈ segment ℝ v w := by
  let _ : IsTopologicalAddGroup E :=
    { continuous_add := continuous_of_indiscreteTopology
      continuous_neg := continuous_of_indiscreteTopology }
  let _ : ContinuousSMul ℝ E := ⟨continuous_of_indiscreteTopology⟩
  let _ : LocallyConvexSpace ℝ E := by
    apply (locallyConvexSpace_iff_exists_convex_subset ℝ E).mpr
    intro x U hU
    refine ⟨univ, Filter.univ_mem, convex_univ, ?_⟩
    rw [IndiscreteTopology.nhds_eq, Filter.mem_top] at hU
    exact hU ▸ Subset.rfl
  have hclosed : IsClosed ({(0 : ℝ), 1} : Set ℝ) :=
    isClosed_singleton.union isClosed_singleton
  obtain ⟨g, hg, hr⟩ := f.exists_extension_range_subset_convexHull hclosed ⟨0, by simp⟩
  refine ⟨g, hg, fun x ↦ ?_⟩
  rw [← convexHull_pair]
  apply convexHull_mono _ (hr (mem_range_self x))
  exact range_subset_iff.mpr fun a ↦ by simpa using hf a

-- Over an empty domain in a nonempty space, even the range requirement alone is impossible.
example (f : C(↥(∅ : Set ℝ), ℝ)) : ¬ ∃ g : C(ℝ, ℝ), range g ⊆ convexHull ℝ (range f) := by
  rintro ⟨g, hg⟩
  have h : range f = ∅ := by simp
  simpa [h] using hg (mem_range_self (f := g) 0)
