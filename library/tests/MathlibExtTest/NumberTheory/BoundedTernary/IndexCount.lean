/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.BoundedTernary.IndexCount
import Mathlib.Tactic.NormNum

open MathlibExt.NumberTheory.BoundedTernary

-- Perfect squares satisfy the local condition at every positive index.
example (a H : ℕ) : (indices (a ^ 2) H).card = H := by
  classical
  have he : indices (a ^ 2) H = Finset.Icc 1 H := by
    refine Finset.filter_eq_self.mpr fun m _ p _ _ _ => ?_
    exact ⟨a, by rw [Nat.cast_pow, sq]⟩
  rw [he, Nat.card_Icc, Nat.add_sub_cancel]
