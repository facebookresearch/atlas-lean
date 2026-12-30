/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AttendanceQueueRegret
import Mathlib.Tactic

open MathlibExt.GameTheory.AttendanceQueueRegret

example (d w : Fin 3 → ℝ) (r : Fin 3 → ℕ) : bill d w ∅ r = 0 := by simp [bill]
