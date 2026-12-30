/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module


import MathlibExt.Combinatorics.SimpleGraph.PlanarGrid.SmallDrawing
import Mathlib.Tactic.NormNum

open SimpleGraph SimpleGraph.PlanarGrid
open MathlibExt.GraphTheory.OpenGardenProblem46634Wanted.Jung renaming ori' → turn

example {V : Type*} [Fintype V] {G : SimpleGraph V} (h : G.IsPlanar) :
    ∃ p : V → Point, General p ∧ Clear p G := by
  obtain ⟨x, y, _, hp, hg⟩ := small_drawing h
  exact ⟨_, hp, hg⟩

example : bitBound 3 = 218 := by decide

example : ∀ ⦃z⦄, z ∈ Segment (0,0) (3,0) → z ∉ Segment (0,1) (3,1) := by
  rw [disjoint_iff (by norm_num [turn]) (by norm_num [turn])
    (by norm_num [turn]) (by norm_num [turn])]
  norm_num [turn]

example : ¬ (∀ ⦃z⦄, z ∈ Segment (0,0) (1,1) → z ∉ Segment (0,1) (1,0)) := by
  rw [disjoint_iff (by norm_num [turn]) (by norm_num [turn])
    (by norm_num [turn]) (by norm_num [turn])]
  norm_num [turn]
