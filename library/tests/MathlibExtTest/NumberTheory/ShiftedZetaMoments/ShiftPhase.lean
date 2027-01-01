/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ShiftedZetaMoments.ShiftPhase
import Mathlib.Tactic.NormNum

/-! # Empty and coincident shifts -/

namespace MathlibExtTest.NumberTheory.ShiftedZetaMoments

open MathlibExt.NumberTheory.ShiftedZetaMoments

example (n : ℕ) : shiftSum (m := 0) (fun _ => 1) (fun _ => 0) n = 0 := by
  simp [shiftSum]

example (n : ℕ) (t : ℝ) :
    ‖shiftSum (m := 2) (fun _ => 1) (fun _ => t) n‖ ^ 2 = 4 := by
  rw [norm_shiftSum_sq]
  norm_num [wave, Fin.sum_univ_two]

example (t : ℝ) : wave 4 t = wave 2 t ^ 2 := by
  rw [sq]
  exact wave_mul (by decide : 0 < 2) (by decide : 0 < 2) t

end MathlibExtTest.NumberTheory.ShiftedZetaMoments
