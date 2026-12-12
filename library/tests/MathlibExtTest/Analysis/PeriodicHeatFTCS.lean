/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.PeriodicHeatFTCS

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for periodic FTCS discretization

Negative grid indices, matrix structure, norm attainment, and evolution of a
nonconstant complex impulse on grids of sizes two and three. The size-two test
checks that coincident neighbors both contribute.

Sources: R. J. LeVeque, *Finite Difference Methods for Ordinary and Partial
Differential Equations*, SIAM, 2007, §9.1, pp. 183–184,
https://doi.org/10.1137/1.9780898717839; J. C. Strikwerda, *Finite Difference
Schemes and Partial Differential Equations*, 2nd ed., SIAM, 2004, §6.3,
pp. 139–142, https://doi.org/10.1137/1.9780898717938.
-/

@[expose] public section

namespace MathlibExtTest.Analysis.PeriodicHeatFTCS

open MathlibExt.Analysis.PeriodicHeatFTCSWanted
open scoped Matrix

private def impulse (N : ℕ) : ZMod N → ℂ :=
  fun j => if j = 0 then 1 + Complex.I else 0

private lemma timeStep_pos (N : ℕ) (hN : 0 < N) :
    0 < spatialStep N ^ 2 / 4 := by
  have hx : 0 < spatialStep N :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hN)
  exact div_pos (sq_pos_of_pos hx) (by norm_num)

private lemma mesh_ratio (N : ℕ) (hN : 0 < N) :
    (1 : ℝ) / 4 = (spatialStep N ^ 2 / 4) / spatialStep N ^ 2 := by
  have hx : 0 < spatialStep N :=
    div_pos (mul_pos (by norm_num) Real.pi_pos) (Nat.cast_pos.mpr hN)
  rw [div_right_comm, div_self (pow_ne_zero 2 hx.ne')]

example :
    gridPoint 3 ((-1 : ℤ) : ZMod 3) =
      (↑((-1 : ℝ) * spatialStep 3) : AddCircle (2 * Real.pi)) ∧
    (((secondDifferenceMatrix 3).map (fun a : ℝ => (a : ℂ)) *ᵥ impulse 3) 0 =
      -2 * (1 + Complex.I)) ∧
    (updateMatrix 3 (1 / 4)).IsSymm ∧
    (∃ c : ZMod 3 → ℝ, updateMatrix 3 (1 / 4) = Matrix.circulant c) ∧
    (∃ j : ZMod 3, ‖impulse 3‖ = ‖impulse 3 j‖ ∧
      ∀ k : ZMod 3, ‖impulse 3 k‖ ≤ ‖impulse 3‖) := by
  have h := periodic_heat_ftcs 3 (by decide) (spatialStep 3 ^ 2 / 4) (1 / 4)
    (timeStep_pos 3 (by decide)) (by norm_num) (mesh_ratio 3 (by decide)) (impulse 3)
  refine ⟨?_, ?_, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1 (impulse 3)⟩
  · simpa using h.1 (-1)
  · rw [h.2.1]
    norm_num [impulse, (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (3 : ZMod 3) = 0)]

example : ∃ u : ℕ → ZMod 3 → ℂ, u 0 = impulse 3 ∧
    u 1 0 = (1 + Complex.I) / 2 ∧
    u 1 1 = (1 + Complex.I) / 4 ∧
    u 1 2 = (1 + Complex.I) / 4 ∧
    ∀ n : ℕ, u (n + 1) =
      (updateMatrix 3 (1 / 4)).map (fun a : ℝ => (a : ℂ)) *ᵥ u n := by
  have h := periodic_heat_ftcs 3 (by decide) (spatialStep 3 ^ 2 / 4) (1 / 4)
    (timeStep_pos 3 (by decide)) (by norm_num) (mesh_ratio 3 (by decide)) (impulse 3)
  obtain ⟨u, hu, hf, hg, hm⟩ := h.2.2.2.2.2
  refine ⟨u, hu, ?_, ?_, ?_, hm⟩
  · rw [hf 0 0, hu]
    norm_num [impulse, (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (3 : ZMod 3) = 0)]
    ring
  · rw [hg 0 1, hu]
    norm_num [impulse, (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (3 : ZMod 3) = 0)]
    ring
  · rw [hf 0 2, hu, (by decide : (2 + 1 : ZMod 3) = 0),
      (by decide : (2 - 1 : ZMod 3) = 1)]
    norm_num [impulse, (by decide : (2 : ZMod 3) ≠ 0),
      (by decide : (3 : ZMod 3) = 0)]
    ring

example : ∃ u : ℕ → ZMod 2 → ℂ, u 0 = impulse 2 ∧
    u 1 0 = (1 + Complex.I) / 2 ∧
    u 1 1 = (1 + Complex.I) / 2 ∧
    ∀ n : ℕ, u (n + 1) =
      (updateMatrix 2 (1 / 4)).map (fun a : ℝ => (a : ℂ)) *ᵥ u n := by
  have h := periodic_heat_ftcs 2 (by decide) (spatialStep 2 ^ 2 / 4) (1 / 4)
    (timeStep_pos 2 (by decide)) (by norm_num) (mesh_ratio 2 (by decide)) (impulse 2)
  obtain ⟨u, hu, hf, hg, hm⟩ := h.2.2.2.2.2
  refine ⟨u, hu, ?_, ?_, hm⟩
  · rw [hf 0 0, hu]
    norm_num [impulse, (by decide : (2 : ZMod 2) = 0),
      (by decide : (1 : ZMod 2) ≠ 0)]
    ring
  · rw [hg 0 1, hu, (by decide : (1 + 1 : ZMod 2) = 0)]
    norm_num [impulse, (by decide : (2 : ZMod 2) = 0),
      (by decide : (1 : ZMod 2) ≠ 0)]
    ring

end MathlibExtTest.Analysis.PeriodicHeatFTCS
