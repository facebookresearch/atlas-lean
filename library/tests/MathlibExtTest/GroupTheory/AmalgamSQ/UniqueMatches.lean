/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.UniqueMatches

/-! # A reversed matching interval cannot exceed the overlap bound -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {L : ℤ} {e f : Bool}

example (d : CodedLine T G L e) (d' : CodedLine T G L f) (g : G) (a b c : ℤ)
    (h : ∀ k, a ≤ k → k ≤ b → d.path k = g • d'.path (c - k)) : b - a ≤ 4800 * L := by
  by_contra he
  have := CodedLine.phase d.spacing d'.spacing d.run (fun i => (d'.run i).smul g)
    (a := a) (b := b) (r := true) (c := c) h (by omega)
  cases this.2.1
