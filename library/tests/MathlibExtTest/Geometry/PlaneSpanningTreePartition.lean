/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.PlaneSpanningTreePartition

/-! The smallest allowed instance of the conjecture does admit a partition. -/

open MathlibExt.Geometry.PlaneSpanningTreePartitionOpenGardenProblem37086Wanted

example (p : Fin 2 → ℝ × ℝ) : InGeneralPosition p ↔ Function.Injective p := by
  refine ⟨And.left, fun hp => ⟨hp, ?_⟩⟩
  intro i j k hij hjk hik
  omega

example (p : Fin 2 → ℝ × ℝ) : IsPlaneSpanningTreePartition p (fun _ _ => (0 : Fin 1)) := by
  refine ⟨fun _ _ => rfl, fun k => ⟨?_, ?_⟩⟩
  · have he : (SimpleGraph.fromRel fun _ _ : Fin 2 => (0 : Fin 1) = k) =
        SimpleGraph.completeGraph (Fin 2) := by
      ext i j
      simp [Subsingleton.elim k 0]
    rw [he]
    exact ⟨SimpleGraph.connected_top, SimpleGraph.IsAcyclic.of_card_le_two (by simp)⟩
  · intro i j i' j' hij _ hii' _ hji'
    omega
