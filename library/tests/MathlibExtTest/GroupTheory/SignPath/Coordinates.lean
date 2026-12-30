/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SignPath.Coordinates

open MathlibExt.GroupTheory.SignPath

example : cross (1, 0, 0) (0, 1, 0) = (1, 0, 0) := by
  ext <;> simp [cross]

example : form 0 0 1 = 0 ∧ form 1 0 1 = 0 ∧ form 2 0 1 = 1 ∧ form 3 0 1 = 1 := by
  decide

example : Nat.card G = 153055008 := card_group

example (d : D) (v : V) : MulAut.conj (diag d) (lift v) = lift (act d v) := by
  rw [conj_diag]
  simp [lift]

example : ¬ Commute (lift X) (lift Y) := by
  rw [lifts_commute]
  intro h
  have e := congrArg Prod.fst h
  simp [cross, X, Y, plane] at e

example : Commute (lift Y) (lift (T 1)) := by
  rw [lifts_commute, Y, T, plane_point]
  simp [form]
