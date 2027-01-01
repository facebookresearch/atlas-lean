/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FiniteShearEstimate
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Finset

-- Modulo four, all six shears are trivial. The estimate still controls a non-generator.
example (f : Multiplicative (ZMod 4) → ℝ) :
    (∑ h, ‖f (h * Multiplicative.ofAdd 2) - f h‖ ^ 2) ≤
      24000000 * ∑ h, ‖f (h * Multiplicative.ofAdd 1) - f h‖ ^ 2 := by
  have h := FiniteShear.energy_le (fun _ => (1 : ZMod 4)) (fun _ _ => AddEquiv.refl _)
    (by intro b j; simp [nsmul_eq_mul, show (4 : ZMod 4) = 0 by decide])
    Multiplicative.ofAdd (fun _ _ => rfl)
    (fun _ _ => 1) (by intros; simp) f 2 ⟨1, 1, by norm_num⟩
  simp at h ⊢
  linarith
