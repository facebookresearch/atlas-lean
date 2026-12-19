/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.ConradFiniteLevels

open Filter

-- Repeated values in the initial segment do not obstruct finiteness.
private def a : ℕ → ℤ | 0 => 1 | 1 => 1 | n + 2 => 2 * a (n + 1) - 3 * a n
example : {n | a n = 1}.Finite ∧ a 0 = 1 ∧ a 1 = 1 ∧ a 5 = 1 :=
  ⟨(LinearRecurrence.conrad_finite_levels (u := a) rfl rfl (fun _ ↦ rfl)).1 1, by decide⟩
