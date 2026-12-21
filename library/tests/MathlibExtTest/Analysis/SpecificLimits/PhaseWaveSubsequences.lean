/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.SpecificLimits.PhaseWaveSubsequences
import Mathlib.Analysis.Real.Pi.Irrational

open Filter Set Topology Real Complex

example : phaseWave 0 0 = 1 ∧ phaseWave π 0 = -1 := by
  simp [phaseWave, Circle.coe_exp]

-- Opposite phases stay distance two apart even at the other endpoint.
example : dist (phaseWave 0 1) (phaseWave π 1) = 2 := by
  rw [dist_phaseWave]
  simp [Circle.coe_exp, dist_eq_norm]
  rw [show (1 : ℂ) + 1 = (2 : ℝ) by norm_num, Complex.norm_real]
  norm_num
-- Step two gives a different irrational rotation; the same subsequence works on the whole line.
example : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    TendstoUniformly (fun k => phaseWave ((φ k : ℝ) * 2)) (phaseWave π) atTop := by
  apply exists_uniform_phase_subsequence
  rw [show (2 : ℝ) / (2 * π) = π⁻¹ by field_simp]
  exact irrational_pi.inv

example : UniformEquicontinuous (fun (n : ℕ) (x : Icc (0 : ℝ) 1) => phaseWave n x) ∧
    ‖phaseWave 0 1‖ = 1 :=
  ⟨phaseWave_unit_interval_subsequences.2.1,
    by simpa only [Nat.cast_zero, Subtype.coe_mk] using
      phaseWave_unit_interval_subsequences.1 0 ⟨1, zero_le_one, le_rfl⟩⟩

example : ∃ φ : ℕ → ℕ, StrictMono φ ∧
    TendstoUniformlyOn (fun k => phaseWave (φ k)) (phaseWave (π / 2)) atTop (Icc 0 1) :=
  phaseWave_unit_interval_subsequences.2.2 (π / 2)
