/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.PlanarKernelDegreeBounded.Grid

open MetaMathlibExt.Complexity.NPComplete.PlanarKernelDegreeBounded Grid

example : (ArrayData.mk 0 1 (fun _ _ => 0)).arcs = [] := rfl

example (m : ℕ → ℕ → ℕ) : WellFormed (ArrayData.mk 1 1 m).graph :=
  ArrayData.wellFormed _

example (m : ℕ → ℕ → ℕ) : (40, 25) ∈ (ArrayData.mk 2 1 m).arcs := by
  let g := ArrayData.mk 2 1 m
  exact (g.outgoing (r := 1) (c := 0) (i := 0) (y := 25) (by simp [g]) (by simp [g])
    (by decide)).mpr (.inr (.inr ⟨rfl, by decide, rfl⟩))

example (m : ℕ → ℕ → ℕ) : (41, 35) ∈ (ArrayData.mk 1 2 m).arcs := by
  let g := ArrayData.mk 1 2 m
  exact (g.outgoing (r := 0) (c := 1) (i := 1) (y := 35) (by simp [g]) (by simp [g])
    (by decide)).mpr (.inr (.inl ⟨rfl, by decide, rfl⟩))
