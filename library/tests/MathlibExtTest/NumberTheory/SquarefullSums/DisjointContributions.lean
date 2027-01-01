/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SquarefullSums.DisjointContributions

/-!
# An arbitrarily large unscaled reciprocal sum
-/

open MathlibExt.NumberTheory.SquarefullSums

open Finset Filter Real

example : Rich {n | ∃ a b, Nat.IsKFull 2 a ∧ Nat.IsKFull 2 b ∧ n = a + b} := by
  intro C
  obtain ⟨J, hJ, h⟩ := ((tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop C) |>.and (many_sums 1)).exists
  obtain ⟨s, hs, h⟩ := h
  rw [one_mul] at h
  exact ⟨s, fun n hn => (hs n hn).2, lt_of_le_of_lt hJ h⟩
