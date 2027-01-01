/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.Rotations

/-! # Stabilizers and axes at a placement -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V G X : Type*} {T : Tree V} [Group G] [MulAction G V] [MulAction G X] {δ : ℕ}
    {R : Rotations T G δ} {S : X → Set V} (d : R.Placement S)

example {i : X} {g : G} (h : g ∈ d.group i) (x : V) (hx : g • x = x) : g = 1 := by
  apply d.trivial_of_bounded h
  refine ⟨x, 0, fun n => ?_⟩
  have he : g ^ n • x = x := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', mul_smul, ih, hx]
  simp [he]

example {i : X} {g : G} {A : Set V} (h : R.rot A g) :
    g ∈ d.group i ∨ T.Thin (2 * δ + 3) A (T.near (T.hull (d.covered i))) := by
  by_cases he : g ∈ d.group i
  · exact Or.inl he
  · exact Or.inr ((d.thin_hull h he).near (R.convex h) (T.convex_hull _))
