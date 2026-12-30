/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Kloosterman.StationaryPhase

open MetaMathlibExt.Kloosterman Finset

example (ψ : AddChar (ZMod 8) ℂ) (hp : ψ.IsPrimitive) :
    ‖complete ψ 1 1‖ ≤ (stationary (1 : ZMod 8) 1 4).card :=
  norm_complete_stationary ψ hp 1 1 4 (by decide)

example (ψ : AddChar (ZMod 27) ℂ) (hp : ψ.IsPrimitive) (a : ZMod 27) :
    (27 : ℝ) * ‖complete ψ a 1‖ ≤
      (stationary a 1 9).card * Real.sqrt (27 * #{t : ZMod 27 | 3 ^ 2 * t = 0}) := by
  have hu : IsUnit (2 * (1 : ZMod 27)) := by
    rw [mul_one]
    exact ⟨⟨2, 14, by decide, by decide⟩, rfl⟩
  simpa only [ZMod.card, Nat.cast_ofNat] using
    stationary_quadratic ψ hp a 1 9 3 (by decide) (by decide) (by decide) hu
