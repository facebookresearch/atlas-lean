/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Calculus.OrientedZeroHyperplane
import Mathlib.Analysis.Calculus.FDeriv.Linear

open OrientedZeroHyperplane Set Filter
open scoped Topology Gradient

-- The half-space argument only needs differentiability along one line; this function has kinks
-- away from that line's origin, where x=0 and y≠0.
private noncomputable def kink (p : ℝ × ℝ) : ℝ := p.2 * (1 + |p.1|)

example : 0 < kink (3, 2) ∧ kink (-3, -2) < 0 := by
  let L := ContinuousLinearMap.snd ℝ ℝ ℝ
  have h0 (z : ℝ × ℝ) : kink z = 0 ↔ L z = 0 := by
    have hn : (1 : ℝ) + |z.1| ≠ 0 := by positivity
    simp [kink, L, hn]
  have hc : Continuous kink := by unfold kink; fun_prop
  obtain ⟨hp, hn⟩ := signs_on_half_spaces (f := kink) L hc.continuousOn (fun z => (h0 z).mp)
    ((h0 0).mpr (map_zero L)) (v := ((0, 1) : ℝ × ℝ)) (d := 1) (by norm_num [L]) (by
      simpa [kink] using hasDerivAt_id' (0 : ℝ)) zero_lt_one
  exact ⟨hp _ (by norm_num [L]), hn _ (by norm_num [L])⟩

-- The Euclidean gradient hypothesis is realized by the second coordinate projection.
example : let P := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1
    (∀ p, 0 < p 1 → 0 < P p) ∧ ∀ p, p 1 < 0 → P p < 0 := by
  let v := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) v
  have hL : HasGradientAt L v 0 := hasGradientAt_iff_hasFDerivAt.mpr L.hasFDerivAt
  have heq : (L : EuclideanSpace ℝ (Fin 2) → ℝ) = EuclideanSpace.proj 1 := by
    funext p; simp [L, v, InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
  obtain ⟨hp, hn⟩ := signs_of_vertical_gradient L.continuous.continuousOn
    (by rw [heq]; intro p; rfl) hL.gradient
  rw [heq] at hp hn
  exact ⟨hp, hn⟩
