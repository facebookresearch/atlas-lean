/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051
import Mathlib.Tactic.NormNum

open MathlibExt.GraphTheory.PlanarGraphLinearVolumeGridDrawingAMR54Problem0051Wanted

example : ∃ c : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V), G.IsPlanar →
    ∃ p, IsGridDrawing3 G p ∧ HasVolumeAtMost p (c * Fintype.card V) :=
  planarGraphsHaveLinearVolumeGridDrawings_holds

example (p : Fin 1 → Fin 3 → ℤ) : HasVolumeAtMost p 1 := by
  refine ⟨p 0, p 0, ?_, ?_⟩
  · intro v i
    rw [Subsingleton.elim v 0]
    exact ⟨le_rfl, le_rfl⟩
  · simp

example (G : SimpleGraph (Fin 3)) (h : G.Adj 0 2) :
    ¬IsGridDrawing3 G (fun v _ ↦ v.val) := by
  intro hp
  apply hp.2.1 0 2 1 h (by decide) (by decide)
  rw [segment_eq_image_lineMap]
  refine ⟨1 / 2, by norm_num, ?_⟩
  funext i
  norm_num [AffineMap.lineMap_apply_module, toReal]
