/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.HyperplaneSaturation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.NormNum

open MathlibExt.Geometry InfiniteTransversalsSpannedHyperplanesWanted.ITSP

-- A single point on a line spans one point, not two: the empty span must not count.
example {H : AffineSubspace ℝ (Fin 2 → ℝ)} (hH : IsAffineHyperplane 2 H)
    {x : Fin 2 → ℝ} (hx : x ∈ H) {γ : ℝ} (hγ : 0 < γ) :
    IsSaturatedHyperplane {x} H γ ↔ γ ≤ 1 := by
  have hinter : {x} ∩ (H : Set (Fin 2 → ℝ)) = {x} :=
    Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hx)
  have hflats : {F : AffineSubspace ℝ (Fin 2 → ℝ) | Module.finrank ℝ F.direction = 2 - 2 ∧
      ∃ T ⊆ ({x} : Set (Fin 2 → ℝ)), T.Nonempty ∧ affineSpan ℝ T = F} = {{x}} := by
    ext F
    constructor
    · rintro ⟨_, T, hT, hne, rfl⟩
      rw [hne.subset_singleton_iff.mp hT, AffineSubspace.affineSpan_singleton]
      exact Set.mem_singleton _
    · rintro (rfl : F = {x})
      exact ⟨by simp, {x}, Set.Subset.rfl, Set.singleton_nonempty _, by simp⟩
  simp only [IsSaturatedHyperplane, hinter, hflats]
  simp [hH, hγ]

-- In three dimensions two distinct points in the plane span one line, with threshold 1/4.
example {H : AffineSubspace ℝ (Fin 3 → ℝ)} (hH : IsAffineHyperplane 3 H)
    {x y : Fin 3 → ℝ} (hx : x ∈ H) (hy : y ∈ H) (hxy : x ≠ y) {γ : ℝ} (hγ : 0 < γ) :
    IsSaturatedHyperplane {x, y} H γ ↔ γ ≤ 1 / 4 := by
  have hinter : {x, y} ∩ (H : Set (Fin 3 → ℝ)) = {x, y} :=
    Set.inter_eq_left.mpr (Set.pair_subset hx hy)
  have hflats : {F : AffineSubspace ℝ (Fin 3 → ℝ) | Module.finrank ℝ F.direction = 3 - 2 ∧
      ∃ T ⊆ ({x, y} : Set (Fin 3 → ℝ)), T.Nonempty ∧ affineSpan ℝ T = F} =
      {affineSpan ℝ ({x, y} : Set (Fin 3 → ℝ))} := by
    ext F
    constructor
    · rintro ⟨hr, T, hT, hne, rfl⟩
      rcases hne.subset_pair_iff_eq.mp hT with rfl | rfl | rfl
      case inr.inr => exact Set.mem_singleton _
      all_goals
        rw [AffineSubspace.affineSpan_singleton, AffineSubspace.direction_singleton,
          finrank_bot] at hr
        exact absurd hr Nat.zero_ne_one
    · rw [Set.mem_singleton_iff]
      rintro rfl
      refine ⟨?_, {x, y}, Set.Subset.rfl, Set.insert_nonempty _ _, rfl⟩
      rw [direction_affineSpan, vectorSpan_pair]
      exact finrank_span_singleton (vsub_ne_zero.mpr hxy)
  simp only [IsSaturatedHyperplane, hinter, hflats]
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
  norm_num [hH, hγ, Set.ncard_pair hxy]

-- When all points lie outside the hyperplane, the required lower bound is zero.
example {d : ℕ} (hd : 2 ≤ d) {S : Set (Fin d → ℝ)} (hS : S.Finite)
    {H : AffineSubspace ℝ (Fin d → ℝ)} (hH : IsAffineHyperplane d H)
    (h : Disjoint S (H : Set (Fin d → ℝ))) {γ : ℝ} (hγ : 0 < γ) :
    IsSaturatedHyperplane S H γ := by
  refine ⟨hd, hS, hH, hγ, ?_⟩
  simp [Set.disjoint_iff_inter_eq_empty.mp h, zero_pow (show d - 1 ≠ 0 by omega)]
