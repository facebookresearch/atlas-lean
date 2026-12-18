/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Fourier.NoisyLinearity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tests for the noisy cubic identity on characters and a negative constant -/

open BooleanCube

-- Odd-degree characters always fail with deterministic full flips, whereas even-degree
-- characters always pass. This calculation applies to any support and any flip probability.
example {n} (p : Set.Icc (0 : ℝ) 1) (T : Finset (Fin n)) :
    2 * noisyLinearityAccept p (cubeChi n T) - 1 = (1 - 2 * (p : ℝ)) ^ T.card := by
  rw [← noisyLinearity_cubic p (cubeChi_eq_one_or_neg_one T)]
  simp [boolFourierCoeff_cubeChi, ite_pow, ite_mul]

-- The always-negative function fails every test, including at a fully random third query.
example {n} (p : Set.Icc (0 : ℝ) 1) : noisyLinearityAccept p (fun _ : BoolCube n => -1) = 0 := by
  have h := noisyLinearity_cubic (n := n) p (f := fun _ => -1) (fun _ => Or.inr rfl)
  simp [boolFourierCoeff_const, ite_pow, ite_mul] at h
  linarith
