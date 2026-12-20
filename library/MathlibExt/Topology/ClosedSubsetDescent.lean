/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.Sets.OpenCover
import Mathlib.Topology.LocalAtTarget

/-!
# Closed subsets descend along a surjection locally

* `TopologicalSpace.IsOpenCover.isClosed_iUnion_and_preimage_iUnion_eq_of_surjective`: for a
  surjective map `p : Y → X` to a topological space, an open cover `(U i)` of `X` and subsets
  `T i ⊆ X` whose preimages in `U i` are closed in `U i`, with `p⁻¹(T i) = S ∩ p⁻¹(U i)`, the union
  of the `T i` is closed in `X` with inverse image `S`.

The condition on `p⁻¹(T i)` forces `T i ⊆ U i`, as `p` is surjective. A subset of `X` is
determined by its inverse image, so the `T i` agree on overlaps; closedness is then tested on the
cover (`IsOpenCover.isClosed_iff_coe_preimage`).

Reference: the Stacks project, Varieties, Lemma 33.7.10 (Tag 038B), the first sentence of its
proof (the reduction to affine schemes).
-/

@[expose] public section

open TopologicalSpace


/-- **Closed subsets descend along a surjection locally.** Let `X` be a topological space, `Y` a
type, `p : Y → X` a surjective map, `S ⊆ Y` a subset and `(U i)` an open cover of `X`. Suppose
that for every `i` there is a subset `T i ⊆ X` whose preimage in `U i` is closed in `U i`, with
`p⁻¹(T i) = S ∩ p⁻¹(U i)`. Then `⋃ i, T i` is closed in `X` and its inverse image under `p` is
`S`. -/
theorem TopologicalSpace.IsOpenCover.isClosed_iUnion_and_preimage_iUnion_eq_of_surjective
    {X Y : Type*} [TopologicalSpace X] {p : Y → X} (hp : Function.Surjective p) {ι : Type*}
    {U : ι → Opens X} (hU : IsOpenCover U) {S : Set Y} {T : ι → Set X}
    (hTc : ∀ i, IsClosed ((↑) ⁻¹' T i : Set (U i)))
    (hTp : ∀ i, p ⁻¹' T i = S ∩ p ⁻¹' U i) :
    IsClosed (⋃ i, T i) ∧ p ⁻¹' (⋃ i, T i) = S := by
  have hinj : Function.Injective (Set.preimage p) := Set.preimage_injective.2 hp
  -- `T i ⊆ U i`: a point of `T i` is `p y` with `y ∈ p⁻¹(T i) ⊆ p⁻¹(U i)`
  have hTU : ∀ i, T i ⊆ U i := fun i x hx => by
    obtain ⟨y, rfl⟩ := hp x
    have hy : y ∈ p ⁻¹' T i := hx
    rw [hTp] at hy
    exact hy.2
  -- the pieces agree on overlaps
  have hij : ∀ i j, T i ∩ U j = T j ∩ U i := fun i j => hinj (by
    simp only [Set.preimage_inter, hTp]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_preimage]
    tauto)
  have hj : ∀ j, (⋃ i, T i) ∩ U j = T j := fun j => by
    rw [Set.iUnion_inter]
    refine le_antisymm (Set.iUnion_subset fun i => ?_) ?_
    · rw [hij]; exact Set.inter_subset_left
    · intro x hx
      exact Set.mem_iUnion.2 ⟨j, hx, hTU j hx⟩
  refine ⟨hU.isClosed_iff_coe_preimage.2 fun j => ?_, ?_⟩
  · have : ((↑) ⁻¹' ⋃ i, T i : Set (U j)) = (↑) ⁻¹' T j := by
      ext x
      simp only [Set.mem_preimage]
      constructor
      · intro hx; rw [← hj j]; exact ⟨hx, x.2⟩
      · intro hx; exact Set.mem_iUnion.2 ⟨j, hx⟩
    rw [this]
    exact hTc j
  · rw [Set.preimage_iUnion]
    simp only [hTp, ← Set.inter_iUnion, ← Set.preimage_iUnion]
    rw [hU.iSup_set_eq_univ, Set.preimage_univ, Set.inter_univ]
