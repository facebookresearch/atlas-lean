/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.HeteroclinicLoop

/-! # Tests for `MathlibExt.Dynamics.HeteroclinicLoop` -/

open Set

namespace MathlibExtTest.Dynamics.HeteroclinicLoop

open MathlibExt.Dynamics.HeteroclinicLoop
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics (Plane)

/-! ### The lens and its boundary -/

-- The origin lies in the lens, not on the loop.
example : (0 : Plane) ∈ lens := by
  simp [lens]

example : (0 : Plane) ∉ loop := by
  simp [loop]

-- The corner `(1, -1)` and the top `(0, 1)` of the parabola lie on the boundary of the lens.
example : !₂[1, -1] ∈ frontier lens := by
  rw [frontier_lens]
  simp [loop]

example : !₂[0, 1] ∈ frontier lens := by
  rw [frontier_lens]
  norm_num [loop]

-- A point of the line `y = -1` beyond `x = 1` is not on the boundary.
example : !₂[2, -1] ∉ frontier lens := by
  rw [frontier_lens]
  norm_num [loop]

/-! ### Equilibria -/

-- The point `(2, -1)`, outside the closed lens, is an equilibrium too.
example : field !₂[2, -1] = 0 :=
  (field_eq_zero_iff _).2 (Or.inr (Or.inr (Or.inr rfl)))

-- The top `(0, 1)` of the parabola is not an equilibrium.
example : field !₂[0, 1] ≠ 0 := by
  rw [Ne, field_eq_zero_iff]
  simp only [PiLp.ext_iff, Fin.forall_fin_two, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  norm_num

/-! ### Invariance and monotonicity -/

-- The constant solution at the equilibrium `(0, 0)` stays in the lens.
example : MapsTo (fun _ : ℝ => (0 : Plane)) (Ici 0) lens := by
  refine mapsTo_lens (fun t _ => ?_) (by simp [lens])
  have h0 : field 0 = 0 := (field_eq_zero_iff 0).2 (Or.inl rfl)
  simpa [h0] using hasDerivWithinAt_const t (Ici (0 : ℝ)) (0 : Plane)

-- Outside the closed lens `H` can decrease: at the point `(1, 0)`, where `1 - y - 2x² < 0`, the
-- derivative of `H = x²(1 + y) + y²/2` along a solution is `-1/2`.
example {γ : ℝ → Plane} {s : Set ℝ} {t : ℝ} (hγ : HasDerivWithinAt γ (field (γ t)) s t)
    (ht : γ t = !₂[1, 0]) :
    HasDerivWithinAt (fun t => γ t 0 ^ 2 * (1 + γ t 1) + γ t 1 ^ 2 / 2) (-1 / 2) s t := by
  have h := (hasDerivWithinAt_along hγ).2.2
  rw [ht] at h
  convert h using 1
  norm_num

end MathlibExtTest.Dynamics.HeteroclinicLoop
