/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AmalgamSQ.MarkedGalleries

/-! # Disjointness of endpoint sets and the zero-step bound -/

open MathlibExt.GroupTheory.AmalgamSQ

variable {V X : Type*} {T : Tree V} {δ : ℕ} {F : Turns X (Set V)} {S : X → Set V}
    {i j : X} {A B : Set V} {n : ℕ}

example (d : Marking T δ F S) (p : F.Gallery i A j B n) : Disjoint (S i) (S j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have := d.length_le p hx hy
  rw [T.refl] at this
  exact (Nat.not_le.mpr p.pos) this

example (d : Marking T δ F S) (h : Marking.Foreign T δ F S A i)
    {x y : V} (hx : x ∈ S i) (hy : y ∈ S i) : T.Clear δ A x y :=
  d.clear (n := 0) (Or.inl rfl) h hx hy
