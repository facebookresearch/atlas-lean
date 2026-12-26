/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Intervals

/-! # Expanding the hull and changing the base point of an orbit -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V : Type*} {T : Tree V}

example {S A : Set V} (hA : T.Convex A) (h : ∀ x ∈ S, ∀ y ∈ S, T.Clear 1 A x y) :
    T.Thin 5 A (T.near (T.hull S)) :=
  (T.thin_hull h).near hA (T.convex_hull S)

example {G : Type*} [Group G] [MulAction G V] (e : T.Isometric G)
    {g : G} (h : T.Bounded g) (a : G) (y : V) :
    ∃ b : ℕ, ∀ n : ℕ, T.dist y ((a * g * a⁻¹) ^ n • y) ≤ b :=
  (h.conj e a).orbit e y
