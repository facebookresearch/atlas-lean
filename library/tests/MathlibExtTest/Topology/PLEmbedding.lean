/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.PLEmbedding

open MathlibExt.Topology.PLEmbedding MathlibExt.Combinatorics.RationalSimplicialHomologyShared

/-- The unit vector of a vertex that lies in a face of `K` is a point of the realization of `K`. -/
private theorem single_mem_realization {K : Finset (Finset ℕ)} (v : vertices K) {σ : Finset ℕ}
    (hσ : σ ∈ K) (hv : (v : ℕ) ∈ σ) : Pi.single v (1 : ℝ) ∈ realization K :=
  mem_realization.2 ⟨σ, hσ, ⟨v, hv⟩, by
    rw [faceRealization_def]
    exact subset_convexHull ℝ _ ⟨v, hv, rfl⟩⟩

-- The realization of the void complex `∅` is empty.
example : realization (∅ : Finset (Finset ℕ)) = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hx => by
    obtain ⟨σ, hσ, -⟩ := mem_realization.1 hx
    simp at hσ

-- The realization of `{∅}`, the complex whose only face is empty, is empty, so `{∅}` PL-embeds
-- into `ℝ^0`.
example : PLEmbeds ({∅} : Finset (Finset ℕ)) 0 := by
  refine plEmbeds_of_realization_eq_empty (Set.eq_empty_of_forall_notMem fun _ hx => ?_) 0
  obtain ⟨σ, hσ, hne, -⟩ := mem_realization.1 hx
  rw [Finset.mem_singleton.1 hσ] at hne
  exact Finset.not_nonempty_empty hne

-- A single vertex PL-embeds into `ℝ^0`: every point of its realization is `e_0`.
example : PLEmbeds ({∅, {0}} : Finset (Finset ℕ)) 0 := by
  rw [plEmbeds_zero_iff (isSimplicialComplex_iff.2 (by decide))]
  have h0 : (0 : ℕ) ∈ vertices ({∅, {0}} : Finset (Finset ℕ)) :=
    mem_vertices.2 ⟨{0}, by simp, by simp⟩
  have hv (v : vertices ({∅, {0}} : Finset (Finset ℕ))) : v = ⟨0, h0⟩ := by
    obtain ⟨σ, hσ, hvσ⟩ := mem_vertices.1 v.2
    apply Subtype.ext
    simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
    rcases hσ with rfl | rfl
    · simp at hvσ
    · simpa using hvσ
  have hx : ∀ x ∈ realization ({∅, {0}} : Finset (Finset ℕ)), x = Pi.single ⟨0, h0⟩ (1 : ℝ) := by
    intro x hx
    obtain ⟨σ, -, -, hxσ⟩ := mem_realization.1 hx
    rw [faceRealization_def] at hxσ
    have hsub : (fun v : vertices ({∅, {0}} : Finset (Finset ℕ)) => Pi.single v (1 : ℝ)) ''
        {v | (v : ℕ) ∈ σ} ⊆ {Pi.single ⟨0, h0⟩ (1 : ℝ)} := by
      rintro _ ⟨v, -, rfl⟩
      rw [Set.mem_singleton_iff, hv v]
    simpa using convexHull_mono hsub hxσ
  exact fun x hx' y hy' => (hx x hx').trans (hx y hy').symm

-- Two vertices do not PL-embed into `ℝ^0`.
example : ¬ PLEmbeds ({∅, {0}, {1}} : Finset (Finset ℕ)) 0 := by
  rw [plEmbeds_zero_iff (isSimplicialComplex_iff.2 (by decide))]
  intro h
  have h0 : (0 : ℕ) ∈ vertices ({∅, {0}, {1}} : Finset (Finset ℕ)) :=
    mem_vertices.2 ⟨{0}, by simp, by simp⟩
  have h1 : (1 : ℕ) ∈ vertices ({∅, {0}, {1}} : Finset (Finset ℕ)) :=
    mem_vertices.2 ⟨{1}, by simp, by simp⟩
  have := congrFun (h (single_mem_realization ⟨0, h0⟩ (σ := {0}) (by simp) (by simp))
    (single_mem_realization ⟨1, h1⟩ (σ := {1}) (by simp) (by simp))) ⟨0, h0⟩
  simp at this

-- An edge, with its two vertices, PL-embeds into `ℝ^2`.
example : PLEmbeds ({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)) 2 := by
  have hV : vertices ({∅, {0}, {1}, {0, 1}} : Finset (Finset ℕ)) = {0, 1} := by
    ext v
    rw [mem_vertices]
    constructor
    · rintro ⟨σ, hσ, hv⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hσ
      rcases hσ with rfl | rfl | rfl | rfl <;> simp_all
    · intro hv
      exact ⟨{0, 1}, by simp, hv⟩
  exact plEmbeds_of_card_vertices_le (isSimplicialComplex_iff.2 (by decide)) (by simp [hV])

-- The constant map of two vertices to `0 ∈ ℝ^1` is a PL map, but it is not injective, so it is
-- not a PL embedding.
example : IsPLMap ({∅, {0}, {1}} : Finset (Finset ℕ)) 1 (fun _ => 0) ∧
    ¬ IsPLEmbedding ({∅, {0}, {1}} : Finset (Finset ℕ)) 1 (fun _ => 0) := by
  have hK : IsSimplicialComplex ({∅, {0}, {1}} : Finset (Finset ℕ)) :=
    isSimplicialComplex_iff.2 (by decide)
  refine ⟨by simpa using isPLMap_affineMap hK (AffineMap.const ℝ _ 0), fun h => ?_⟩
  have h0 : (0 : ℕ) ∈ vertices ({∅, {0}, {1}} : Finset (Finset ℕ)) :=
    mem_vertices.2 ⟨{0}, by simp, by simp⟩
  have h1 : (1 : ℕ) ∈ vertices ({∅, {0}, {1}} : Finset (Finset ℕ)) :=
    mem_vertices.2 ⟨{1}, by simp, by simp⟩
  have := congrFun (congrArg Subtype.val ((isPLEmbedding_iff.1 h).1
    (a₁ := ⟨_, single_mem_realization ⟨0, h0⟩ (σ := {0}) (by simp) (by simp)⟩)
    (a₂ := ⟨_, single_mem_realization ⟨1, h1⟩ (σ := {1}) (by simp) (by simp)⟩) rfl)) ⟨0, h0⟩
  simp at this
