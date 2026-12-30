/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.Manifold.SphereSimplicity.Slab

/-! # Both collars and an interior point for a translation of the plane -/

open MathlibExt.Topology.Manifold.SphereSimplicity

private noncomputable def sample : Slab ℝ where
  f := shift (1 / 20)
  g := shift (-1 / 20)
  cf := (show Continuous (shift (E := ℝ) (1 / 20)) by unfold shift; fun_prop).continuousOn
  cg := (show Continuous (shift (E := ℝ) (-1 / 20)) by unfold shift; fun_prop).continuousOn
  df := by intro x _; simp [shift, Prod.dist_eq, Real.dist_eq]; grind
  dg := by intro x _; simp [shift, Prod.dist_eq, Real.dist_eq]; grind
  left := by intro x _; exact Prod.ext rfl (by simp [shift]; grind)
  right := by intro x _; exact Prod.ext rfl (by simp [shift]; grind)

example : sample.band (2, -4 + 1 / 20) = sample.f (shift 4 (2, -4 + 1 / 20)) :=
  sample.bottom _ (by change |(-4 : ℝ) + 1 / 20 + 4| ≤ 1 / 10; grind)

example : sample.band (3, -1 / 20) = shift 4 (sample.f (3, -1 / 20)) :=
  sample.top _ (by change |(-1 : ℝ) / 20| ≤ 1 / 10; grind)

example : sample.unband (sample.band (2, -3)) = (2, -3) :=
  sample.unband_band _ (by simp [Slab.strip]; grind)

example : sample.band (sample.unband (1, 5)) = (1, 5) :=
  sample.band_unband _ (by simp; grind)

example : (3, 5) ∉ sample.tile := by
  intro h
  have : (5 : ℝ) + -4 + -1 / 20 ≤ 0 := h.2.2
  grind
