/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.RepeatedRectangleAmplification
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example {X Y R : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    [Fintype R] [Nonempty R] (f : X → Y → Bool) (A : R → Finset X) (B : R → Finset Y)
    (h : ∀ x y, f x y = false → 1 ≤ 𝔼 r, if x ∈ A r ∧ y ∈ B r then (1:ℝ) else 0)
    (g : ∀ x y, f x y = true → (𝔼 r, if x ∈ A r ∧ y ∈ B r then (1:ℝ) else 0) ≤ 0) :
    let Z := univ.filter fun p : X × Y => f p.1 p.2 = false
    ∃ rs : Fin 1 → R,
      let box := (univ.filter fun x => ∀ i, x ∈ A (rs i)) ×ˢ (univ.filter fun y => ∀ i, y ∈ B (rs i))
      Z.card ≤ (box ∩ Z).card := by
  intro Z
  obtain ⟨rs,sz,_⟩ := repeated_rectangle_amplification f A B 1 1 0 1 (by norm_num) (by norm_num) h g
    (by simp)
  exact ⟨rs,by simpa using sz⟩
