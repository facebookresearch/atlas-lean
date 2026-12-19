/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Probability.SubspaceCoordinateSources
import Mathlib.Data.Fin.VecNotation

open Cslib.Probability.SubspaceSource Cslib.Probability.PMF

-- The last bit can depend nonlinearly on the first two. The law on three-bit words
-- still has min-entropy exactly two, not three or merely a lower bound of two.
private def completePair (u : Fin 2 → ZMod 2) : Fin 3 → ZMod 2 :=
  Fin.snoc u (u 0 * u 1)

example : IsGreatest {s : ℝ | ∀ w,
    (((uniformOfFintype (Fin 2 → ZMod 2)).map completePair) w).toReal ≤ (2 : ℝ) ^ (-s)} 2 := by
  have h := (completion_entropy Fin.castSuccEmb completePair (by
    intro u j; exact Fin.snoc_castSucc ..)).2
  exact_mod_cast h

-- An arbitrary choice of one coordinate is insufficient even in dimension one:
-- a coordinate vanishing identically on a nonzero line cannot distinguish the two words.
private def line : Submodule (ZMod 2) (Fin 2 → ZMod 2) := (LinearMap.proj 0).ker

example : ¬ Function.Injective (fun w : line ↦ w.val 0) := by
  let w : line := ⟨![0,1], by rfl⟩
  intro h
  have he : w = 0 := h rfl
  have bad := congrArg (fun v : line ↦ v.val 1) he
  exact (one_ne_zero : (1 : ZMod 2) ≠ 0) bad

-- Both the empty message and a zero-dimensional ambient space are legitimate.
example (W : Submodule (ZMod 2) (Fin 0 → ZMod 2)) :
    ∃ (i : Fin (Module.finrank (ZMod 2) W) ↪ Fin 0)
      (e : W ≃ₗ[ZMod 2] (Fin (Module.finrank (ZMod 2) W) → ZMod 2)),
      ∀ x j, e x j = x.val (i j) := exists_reading W
