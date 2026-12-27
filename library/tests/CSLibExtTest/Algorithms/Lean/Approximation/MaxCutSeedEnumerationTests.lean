/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Algorithms.Lean.Approximation.MaxCutSeedEnumeration
import Mathlib.Algebra.Field.ZMod

/-! # A scored enumeration with two parallel edges

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.4(2), p. 75; the exercise asks about loopless unweighted graphs. The weighted triangle, collision count and loop below are local finite diagnostics.
-/

open Finset Cslib.Algorithms.Lean.MaxCutSeedEnumeration
private abbrev F := ZMod 2
private def order : Fin 2 ≃ F := Equiv.refl _
private def readBit : F →+ ZMod 2 := AddMonoidHom.id _
private def edges : List (Fin 3 × Fin 3 × ℕ) := [(0, 1, 2), (0, 2, 3), (1, 2, 5), (0, 1, 2)]

-- The first and fourth entries count separately. Of four seeds, (0,1) wins with side
-- labels (0,1,0); it cuts weights 2,5,2. The reported charge is four full passes.
example : let r := solve order readBit edges
    r.1 0 = 0 ∧ r.1 1 = 1 ∧ r.1 2 = 0 ∧ r.2 = (9, 16) ∧ (scan r.1 edges).1 = 9 := by decide

-- The constant-one and indeterminate polynomials collide at one of the two field points.
-- The difference is therefore detected by exactly one of the four seeds, not half of them.
example : (univ.filter fun s ↦ side readBit s (1 : Fin 3) ≠ side readBit s (2 : Fin 3)).card = 1 := by decide

-- A loop of arbitrarily high weight would still cost an inspection and score zero.
example (b : ℕ) : scan (side readBit (0, 1)) [((1, 1, b) : Fin 3 × Fin 3 × ℕ)] = (0, 1) := by
  simp [scan]
