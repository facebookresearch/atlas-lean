/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.OddInvolution.OddImages

open MathlibExt.GroupTheory.OddInvolution

-- Killing the first power forces its repetition in every admissible target.
example {F : Type} [Group F] (r x : F) :
    Forced r (fun _ => x) (fun _ => 3) 1 := by
  intro _ _ _ _ _ _ h
  exact h 0 (by decide)

-- For the constant identity sequence no positive lower bound above one can occur.
example {F : Type} [Group F] (r : F) :
    ∃ m, (∀ i, Odd (m i)) ∧ ∀ i, Forced r (fun _ => 1) m i := by
  obtain ⟨m, hm, h⟩ := exists_odd_exponents r (fun _ => 1)
  refine ⟨m, hm, fun i => ?_⟩
  obtain ⟨P, _, _, _, π, _, _, hs⟩ := h (i + 1)
  refine (hs i (Nat.lt_succ_self _)).resolve_left ?_
  rw [map_one, orderOf_one]
  exact not_le.mpr (one_lt_pow₀ (by decide) (by omega))
