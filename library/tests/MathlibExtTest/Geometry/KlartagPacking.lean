/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.KlartagPacking

/-! # The packing bound excludes every nonzero integer vector, including in dimension one. -/

open MathlibExt.Geometry.KlartagPackingWanted.Geometry.KlartagPacking

example : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n →
    let V := EuclideanSpace ℝ (Fin n)
    ∃ φ : V →ₗ[ℝ] V, let E := φ '' Metric.ball (0 : V) 1
      (MeasureTheory.volume E : EReal) = c * n ^ 2 ∧
      ∀ a : Fin n → ℤ, a ≠ 0 → WithLp.toLp 2 (fun i ↦ (a i : ℝ)) ∉ E := by
  obtain ⟨c, hc, h⟩ := klartag_packing
  refine ⟨c, hc, fun n hn ↦ ?_⟩
  obtain ⟨φ, hv, hp⟩ := h n hn
  refine ⟨φ, hv, fun a ha hmem ↦ ?_⟩
  have he := Set.eq_singleton_iff_unique_mem.mp hp
  have hz := he.2 _ ⟨hmem, fun i ↦ ⟨a i, rfl⟩⟩
  apply ha
  funext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) ↦ x i) hz
  simpa using hi
