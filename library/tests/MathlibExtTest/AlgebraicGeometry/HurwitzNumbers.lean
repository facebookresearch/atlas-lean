/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.HurwitzNumbers

/-!
# Tests for Hurwitz numbers

Degree one: there is one point, so every family acts transitively. The genus-zero simple Hurwitz
number of the identity cover uses no simple branch points.
-/

public section

open Equiv MathlibExt.AlgebraicGeometry.Hurwitz

/-- On one point every family of permutations acts transitively. -/
example {ι : Type*} (σ : ι → Perm (Fin 1)) : IsTransitive σ := fun _ _ =>
  ⟨1, Subgroup.one_mem _, Subsingleton.elim _ _⟩

/-- The identity cover of degree one and genus zero has `2·0 - 2 + 1 + 1 = 0` simple branch
points. -/
example : simpleBranchCount 0 (Nat.Partition.indiscrete 1) = 0 := by
  decide

/-- A double cover branched over two points: genus zero, profiles `(2)` over `0` and `∞`, no
additional simple branch points. -/
example : doubleBranchCount 0 (Nat.Partition.indiscrete 2) (Nat.Partition.indiscrete 2) = 0 := by
  decide

/-- The one-part profile `(d)` has trivial automorphism group. -/
example (d : ℕ) (hd : 0 < d) : autCard (Nat.Partition.indiscrete d) = 1 := by
  simp [autCard, Nat.Partition.indiscrete_parts hd.ne']
