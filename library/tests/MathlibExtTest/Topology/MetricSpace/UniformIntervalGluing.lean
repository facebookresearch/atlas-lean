/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.MetricSpace.UniformIntervalGluing

/-! # Gluing at one point and failure when that point belongs to only one piece -/

open Set Metric Real

namespace UniformIntervalGluingTest

private lemma hover : (Iic (0 : ℝ) ∩ Ici 0).Nonempty := ⟨0, le_rfl, le_rfl⟩

private lemma hagree : EqOn (fun _ : ℝ ↦ (0 : ℝ)) id (Iic 0 ∩ Ici 0) := by
  intro x hx
  exact le_antisymm hx.2 hx.1

-- The two pieces can have different tolerances. The inputs here are on opposite sides of zero.
example : dist (0 : ℝ) (1 / 4) < 1 / 4 + 1 := by
  apply dist_lt_add_across_overlapping_intervals ordConnected_Iic ordConnected_Ici hover hagree
    (r := 2) (s := 1) (x := -(1 / 4)) (y := 1 / 4)
  · intro x _ y _ _; norm_num
  · intro x _ y _ hxy; exact hxy
  · norm_num
  · norm_num
  · norm_num [Real.dist_eq]

-- Gluing the zero function on the left and the identity on the right gives the positive part.
example : UniformContinuous (fun x : ℝ ↦ max 0 x) := by
  classical
  have h := uniformContinuousOn_piecewise_of_interval_overlap ordConnected_Iic ordConnected_Ici
    hover uniformContinuous_const.uniformContinuousOn uniformContinuous_id.uniformContinuousOn hagree
  have hu : Iic (0 : ℝ) ∪ Ici 0 = univ := by
    ext x; simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]; exact le_total _ _
  rw [hu, uniformContinuousOn_univ] at h
  convert h using 1
  funext x
  by_cases hx : x ≤ 0
  · simp [piecewise, hx]
  · simp [piecewise, hx, max_eq_right (le_of_not_ge hx)]

-- Agreement on an empty intersection cannot replace nonempty overlap.
open Classical in
example : ¬ ∀ (S T : Set ℝ) (f g : ℝ → ℝ), S.OrdConnected → T.OrdConnected →
    S.Nontrivial → T.Nontrivial → EqOn f g (S ∩ T) →
    UniformContinuousOn f S → UniformContinuousOn g T →
    UniformContinuousOn (S.piecewise f g) (S ∪ T) := by
  intro hall
  obtain ⟨S, T, f, g, hS, hT, sn, tn, hd, hf, hg, hn⟩ :=
    exists_disjoint_intervals_discontinuous_gluing
  have he : EqOn f g (S ∩ T) := fun _ hx ↦ (disjoint_left.mp hd hx.1 hx.2).elim
  exact hn (hall S T f g hS hT sn tn he hf hg).continuousOn

end UniformIntervalGluingTest
