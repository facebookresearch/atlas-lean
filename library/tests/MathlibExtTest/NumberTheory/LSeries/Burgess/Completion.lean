/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LSeries.Burgess.Completion

open Finset

-- The interval may cover several periods, also for even composite level.
example (χ : DirichletCharacter ℂ 12) (h : χ.IsPrimitive) (x : ZMod 12) :
    ‖∑ i ∈ range 39, χ (x + i)‖ ≤ Real.sqrt 12 * (1 + Real.log 12) := by
  have hn : χ ≠ 1 := fun he => by
    have h1 := DirichletCharacter.eq_one_iff_conductor_eq_one.mp he
    rw [show χ.conductor = 12 from h] at h1
    contradiction
  simpa using h.norm_interval_le hn x 39
