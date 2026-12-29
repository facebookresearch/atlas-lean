/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Electromagnetism.EmptyCavityField
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith

/-! # Tests for electrostatic shielding -/

open WantedExt.Physics InnerProductSpace Metric Set

private abbrev Point := EuclideanSpace ℝ (Fin 3)

-- A spherical cavity at arbitrary voltage: in particular the field at its center is zero.
example (x : Point) (r V : ℝ) (hr : 0 < r) (φ : Point → ℝ)
    (hc : ContinuousOn φ (closedBall x r)) (hh : HarmonicOnNhd φ (ball x r))
    (hw : ∀ y ∈ sphere x r, φ y = V) : φ x = V ∧ gradient φ x = 0 := by
  have h := electricField_vanishes_in_emptyCavity (ball x r) isOpen_ball
    ⟨x, mem_ball_self hr⟩ isBounded_ball φ (by rwa [closure_ball x hr.ne']) hh V
    (by rwa [frontier_ball x hr.ne'])
  exact ⟨h.1 x (subset_closure (mem_ball_self hr)), neg_eq_zero.mp (h.2 x (mem_ball_self hr))⟩

-- A union of two balls need not be connected. Both centers have the same potential.
example (x y : Point) (V : ℝ) (φ : Point → ℝ)
    (hc : ContinuousOn φ (closure (ball x 1 ∪ ball y 1)))
    (hh : HarmonicOnNhd φ (ball x 1 ∪ ball y 1))
    (hw : ∀ z ∈ frontier (ball x 1 ∪ ball y 1), φ z = V) : φ x = φ y := by
  have hx : x ∈ ball x 1 ∪ ball y 1 := Or.inl (mem_ball_self one_pos)
  have hy : y ∈ ball x 1 ∪ ball y 1 := Or.inr (mem_ball_self one_pos)
  have h := electricField_vanishes_in_emptyCavity _ (isOpen_ball.union isOpen_ball)
    ⟨x, hx⟩ (isBounded_ball.union isBounded_ball) φ hc hh V hw
  exact (h.1 x (subset_closure hx)).trans (h.1 y (subset_closure hy)).symm
