/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.PlanarFloquet

/-! The zero system has a returning nonzero solution; the two roots can coincide. -/

open Polynomial

example (T : ℝ) : ∃ Φ : ℝ → Matrix (Fin 2) (Fin 2) ℝ, Φ 0 = 1 ∧
    (∀ t, HasDerivAt Φ 0 t) ∧ (Φ T).charpoly = (X - 1) * (X - 1) := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hn : v ≠ 0 := by intro h; simpa [v] using congrFun h 0
  simpa using PlanarFloquet.exists_fundamental_charpoly (A := fun _ ↦ 0) continuous_const
    (v := fun _ ↦ v) (T := T) hn rfl (fun t ↦ by simpa using hasDerivAt_const t v)
