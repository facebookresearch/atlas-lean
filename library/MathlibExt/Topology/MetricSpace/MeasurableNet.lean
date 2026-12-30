/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
Countable Borel partition step: a measurable nearest-index map on a separable
pseudometric space. Used to replace arbitrary approximation maps by Borel ones.
-/

@[expose] public section

noncomputable section

theorem Metric.exists_measurable_index_dist_lt {B : Type*} [PseudoMetricSpace B]
    [TopologicalSpace.SeparableSpace B] [MeasurableSpace B] [BorelSpace B]
    (b₀ : B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (u : ℕ → B) (ι : B → ℕ), u 0 = b₀ ∧ Measurable ι ∧ ι b₀ = 0 ∧
      ∀ x, dist x (u (ι x)) < δ := by
  have : Nonempty B := ⟨b₀⟩
  classical
  let u : ℕ → B
    | 0 => b₀
    | k + 1 => TopologicalSpace.denseSeq B k
  have hex : ∀ x, ∃ k, x ∈ Metric.ball (u k) δ := by
    intro x
    obtain ⟨k, hk⟩ := Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq B) x δ hδ
    exact ⟨k + 1, hk⟩
  exact ⟨u, fun x => Nat.find (hex x), rfl,
    measurable_find hex (fun _ => Metric.isOpen_ball.measurableSet),
    (Nat.find_eq_zero (hex b₀)).2 (Metric.mem_ball_self hδ),
    fun x => Nat.find_spec (hex x)⟩
