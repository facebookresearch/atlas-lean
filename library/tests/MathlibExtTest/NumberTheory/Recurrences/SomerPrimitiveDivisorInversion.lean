/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.SomerPrimitiveDivisorInversion
import Mathlib.Data.Nat.Totient

open Filter MetaMathlibExt.Somer

-- An exact linear divisor sum permits zero error.
example : ∀ᶠ n : ℕ in atTop, 0 < (n.totient : ℝ) := by
  apply eventually_pos_of_divisor_sum (c := 1) (A := 0) _ one_pos
  exact Eventually.of_forall fun n ↦ by simp [← Nat.cast_sum, Nat.sum_totient]
