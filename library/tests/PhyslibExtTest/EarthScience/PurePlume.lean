/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.EarthScience.PurePlume
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A nonzero pure plume

Check the volume-flux coefficient at height eight on an explicit similarity solution.

## i. Overview

Take `R(z) = z`, `w(z) = z ^ (-1/3)`, `b(z) = (4/3) z ^ (-5/3)` and `α = 5/6`.
The speed and buoyancy are singular at the source. Only the three bulk fluxes
enter the one-sided limits.

## ii. Key results

The flux definitions give `Q(8) = 32π`. The example checks the three budgets and
source limits before applying `EarthScience.purePlume_volumeFlux`.

## iii. Table of contents

- A. A plume with source buoyancy flux `4π/3`

## iv. References

- `PhyslibExt.EarthScience.PurePlume`
-/

open EarthScience Filter Real Topology

/-! ## A. A plume with source buoyancy flux `4π/3` -/

example :
    32 * π = 6 / 5 * (9 / 10 : ℝ) ^ (1 / 3 : ℝ) * π ^ (2 / 3 : ℝ) *
      (5 / 6 : ℝ) ^ (4 / 3 : ℝ) * (4 * π / 3) ^ (1 / 3 : ℝ) * (8 : ℝ) ^ (5 / 3 : ℝ) := by
  let w : ℝ → ℝ := fun z => z ^ (-1 / 3 : ℝ)
  let b : ℝ → ℝ := fun z => 4 / 3 * z ^ (-5 / 3 : ℝ)
  let Q : ℝ → ℝ := fun z => π * z ^ (5 / 3 : ℝ)
  let M : ℝ → ℝ := fun z => π * z ^ (4 / 3 : ℝ)
  have hQ (z : ℝ) (hz : 0 < z) : Q z = π * z ^ 2 * w z := by
    dsimp [Q, w]
    rw [show (5 / 3 : ℝ) = 2 + -1 / 3 by norm_num, rpow_add hz, rpow_two, mul_assoc]
  have hM (z : ℝ) (hz : 0 < z) : M z = π * z ^ 2 * w z ^ 2 := by
    dsimp [M, w]
    rw [← rpow_mul_natCast hz.le, show (4 / 3 : ℝ) = 2 + -1 / 3 * ↑(2 : ℕ) by norm_num,
      rpow_add hz, rpow_two, mul_assoc]
  have hB (z : ℝ) (hz : 0 < z) : 4 * π / 3 = Q z * b z := by
    dsimp [Q, b]
    rw [mul_mul_mul_comm π, ← rpow_add hz, show (5 / 3 : ℝ) + -5 / 3 = 0 by norm_num,
      rpow_zero]
    ring
  have vanishes {p : ℝ} (hp : 0 < p) :
      Tendsto (fun z : ℝ => π * z ^ p) (𝓝[>] 0) (𝓝 0) := by
    have h := ((continuous_rpow_const hp.le).const_mul π).tendsto 0
    simpa [zero_rpow hp.ne'] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have hdQ (z : ℝ) (hz : 0 < z) : HasDerivAt Q (2 * π * z * (5 / 6) * w z) z := by
    convert (hasDerivAt_rpow_const (p := 5 / 3) (.inl hz.ne')).const_mul π using 1
    rw [show (5 / 3 : ℝ) - 1 = 1 + -1 / 3 by norm_num, rpow_add hz, rpow_one]
    dsimp [w]
    ring
  have hdM (z : ℝ) (hz : 0 < z) : HasDerivAt M (π * z ^ 2 * b z) z := by
    convert (hasDerivAt_rpow_const (p := 4 / 3) (.inl hz.ne')).const_mul π using 1
    rw [show (4 / 3 : ℝ) - 1 = 2 + -5 / 3 by norm_num, rpow_add hz, rpow_two]
    dsimp [b]
    ring
  have h := purePlume_volumeFlux (R := id) (w := w) (b := b) (Q := Q) (M := M)
    (B := fun _ => 4 * π / 3) (cR := 1) (cw := 1) (r := 1) (s := -1 / 3)
    (α := 5 / 6) (F₀ := 4 * π / 3) zero_lt_one zero_lt_one (by norm_num) (by positivity)
    (fun _ _ => by simp) (fun _ _ => by simp [w]) hQ hM hB
    (vanishes (by norm_num)) (vanishes (by norm_num)) tendsto_const_nhds hdQ hdM
    (fun z _ => hasDerivAt_const z _) (show (0 : ℝ) < 8 by norm_num)
  refine Eq.trans ?_ h
  dsimp [Q]
  rw [show (8 : ℝ) = 2 ^ 3 by norm_num, ← rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (↑(3 : ℕ) : ℝ) * (5 / 3) = ↑(5 : ℕ) by norm_num, rpow_natCast]
  ring
