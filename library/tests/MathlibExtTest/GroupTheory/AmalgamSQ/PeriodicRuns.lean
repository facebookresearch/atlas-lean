/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.PeriodicRuns

/-! # Reflection of a half-open run and recovery of its endpoints -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {x y : ℤ → V}

example (h : Run G 2 x 5 16) : Run G 2 (fun i => x (20 - i)) 5 16 :=
  h.reparam true 20

example {a b : ℤ} (h : Run G 2 x 5 16) (h' : Run G 2 y a b)
    (ha : a ≤ 6) (hb : 13 ≤ b) (he : ∀ i, 4 ≤ i → i ≤ 16 → x i = y i) :
    5 = a ∧ 16 = b :=
  h.same_ends h' he (by decide) (by decide) (by omega)
