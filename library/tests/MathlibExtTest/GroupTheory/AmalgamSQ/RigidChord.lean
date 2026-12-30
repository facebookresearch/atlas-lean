/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.RigidChord

/-! # Interpolating the last edge of the preceding chord -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {o : V} {p : G}

example (D : RigidChord T o p) (v : V) (hv : T.On o v (p⁻¹ • o)) (hd : T.dist o v = 1) :
    ∃ M : Model T G (T.dist o (p • o)), M.path (-1) = v := by
  obtain ⟨M, _, hx, ht⟩ := D.model
  refine ⟨M, ht.unique hv ?_⟩
  calc
    T.dist o (M.path (-1)) = T.dist (M.path 0) (M.path (-1)) := by rw [hx]
    _ = T.dist o v := by rw [M.line.dist, hd]; rfl
