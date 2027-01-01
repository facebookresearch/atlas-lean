/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.SIRSModes
import Mathlib.Tactic.NormNum

/-! # Disease-free stability and the homogeneous mass mode -/

open Domains.Biology.Epidemiology.SIRS.Modes Params Matrix

private noncomputable def sample : Params where
  β := 1
  γ := 1
  μ := 1
  κ := 2
  D := fun _ => 1
  pos := by norm_num

example : sample.F (boundary 2) = 0 ∧ sample.stable (boundary 2) :=
  sample.zeroMode 2 (by norm_num) (by norm_num [sample])

-- Stability is not strict in the homogeneous mode, even below threshold.
example (p : Params) (M : ℝ) (hM : 0 < M) :
    0 ∈ spectrum ℂ ((p.shifted (boundary M) 0).map Complex.ofReal) := by
  have hj := (p.linearize (boundary M) M (by simp [boundary]) hM).2
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot, Matrix.eval_charpoly,
    shifted, hj]
  simp [Matrix.det_fin_three, boundary]
