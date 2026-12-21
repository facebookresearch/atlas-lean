/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.FluidDynamics.UpwindPipeScheme
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for the upwind pipe scheme -/

open FluidDynamics.UpwindPipe
open scoped BigOperators

-- Three cells of width `1`, with `a = D = 1` and `dt = 1 / 4` (so `ν = μ = 1 / 4`), inlet `4`.
private def width : {x : ℝ // 0 < x} := ⟨1, one_pos⟩

private noncomputable def u₀ : Fin 3 → ℝ := ![1, 2, 3]

-- The inlet flux is `4 - (1 - 4) = 7` and the outlet flux is `3`.
private theorem flux_inlet : flux 1 1 width 4 u₀ 0 = 7 := by
  norm_num [flux, u₀, width]

private theorem flux_outlet : flux 1 1 width 4 u₀ (Fin.last 3) = 3 := by
  rw [← Fin.succ_last, flux, Fin.cons_succ, Fin.snoc_last]
  norm_num [u₀, Fin.last]

-- The step is `1 + 7 / 4` in the inlet cell, `2 - 1 / 4` in the middle and `3 - 2 / 4` at the
-- outlet, from the fluxes `7`, `0`, `1` and `3`.
example : step 1 1 width (1 / 4) 4 u₀ 0 = 11 / 4 := by
  rw [step_zero u₀]
  norm_num [u₀, width]

example : step 1 1 width (1 / 4) 4 u₀ 1 = 7 / 4 := by
  rw [show (1 : Fin 3) = (0 : Fin 1).succ.castSucc from rfl, step_succ_castSucc u₀]
  norm_num [u₀, width]

example : step 1 1 width (1 / 4) 4 u₀ 2 = 5 / 2 := by
  rw [show (2 : Fin 3) = Fin.last 2 from rfl, step_last u₀]
  norm_num [u₀, width, Fin.last]

-- The theorem gives the nonnegativity for these data.
example (i : Fin 3) : 0 ≤ step 1 1 width (1 / 4) 4 u₀ i :=
  ((upwind_pipe_positivity (n := 1) width (by norm_num) zero_le_one zero_le_one
    (by norm_num)).1 (by norm_num [width])).2 u₀ (fun j => by fin_cases j <;> norm_num [u₀]) i

-- The inventory grows by `dt` times inlet minus outlet flux: `(1 / 4) * (7 - 3) = 1`.
example : (∑ i, (width : ℝ) * step 1 1 width (1 / 4) 4 u₀ i) - ∑ i, (width : ℝ) * u₀ i = 1 := by
  rw [(upwind_pipe_positivity (n := 1) width (by norm_num) zero_le_one zero_le_one
    (by norm_num : (0 : ℝ) ≤ 4)).2 u₀, flux_inlet, flux_outlet]
  norm_num

-- Beyond the condition (`ν = μ = 1`, so `ν + 2 * μ = 3`) nonnegative data can turn negative:
-- the inlet cell becomes `(1 - 1 - 2) * 1 = -2`.
example : step 1 1 width 1 0 ![(1 : ℝ), 0, 0] 0 = -2 := by
  rw [step_zero]
  norm_num [width]

-- With two cells (`n = 0`) there is no interior cell, and the outlet cell has the inlet cell as
-- its upwind neighbour: for `a = 1`, `D = 0` and `dt = 1 / 2` it averages the two cells.
example (g : ℝ) (u : Fin 2 → ℝ) :
    step 1 0 width (1 / 2) g u (Fin.last 1) = 1 / 2 * u 0 + 1 / 2 * u 1 := by
  rw [step_last u]
  norm_num [width, Fin.last]
