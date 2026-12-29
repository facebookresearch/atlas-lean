/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.DataStructures.DynamicPartialSums
import Mathlib.Data.ZMod.Defs
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fin.VecNotation

/-!
# Dynamic partial sums tests
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

-- Elements of `ZMod (2 ^ 3)` are encoded in exactly three bits.
example (n : ℕ) : (dynamicPartialSums (ZMod (2 ^ 3)) n).1 = 3 := by
  simp only [dynamicPartialSums, ZMod.card]
  exact Nat.clog_pow 2 3 Nat.one_lt_two

-- The encoding width always suffices for the group's elements.
example {G : Type} [AddGroup G] [Fintype G] (n : ℕ) :
    Fintype.card G ≤ 2 ^ (dynamicPartialSums G n).1 :=
  Nat.le_pow_clog Nat.one_lt_two _

-- The initial array is zero, so every prefix sum starts at zero.
example (i : Fin 4) :
    (dynamicPartialSums (ZMod 5) 4).2.2.2 (dynamicPartialSums (ZMod 5) 4).2.1 i = 0 := by
  revert i
  decide

private def afterTwoUpdates : Fin 3 → ZMod 5 :=
  let P := dynamicPartialSums (ZMod 5) 3
  P.2.2.1 (P.2.2.1 P.2.1 (1, 2)) (2, 4)

-- An update overwrites one entry; prefix sums add the entries up to the queried index.
example : afterTwoUpdates = ![0, 2, 4] := by decide
example : (dynamicPartialSums (ZMod 5) 3).2.2.2 afterTwoUpdates 0 = 0 := by decide
example : (dynamicPartialSums (ZMod 5) 3).2.2.2 afterTwoUpdates 1 = 2 := by decide
example : (dynamicPartialSums (ZMod 5) 3).2.2.2 afterTwoUpdates 2 = 1 := by decide

-- An update sets the entry rather than adding to it.
example :
    let P := dynamicPartialSums (ZMod 5) 3
    P.2.2.1 (P.2.2.1 P.2.1 (1, 2)) (1, 3) = ![0, 3, 0] := by
  decide

-- Over a non-commutative group, a prefix sum adds the entries from left to right.
private abbrev S3 := Additive (Equiv.Perm (Fin 3))

private def σ : S3 := Additive.ofMul (Equiv.swap 0 1)
private def τ : S3 := Additive.ofMul (Equiv.swap 1 2)

example : σ + τ ≠ τ + σ := by decide

example : (dynamicPartialSums S3 2).2.2.2 ![σ, τ] 1 = σ + τ := by
  simp [dynamicPartialSums, List.ofFn_succ]

end Cslib.Algorithms.Lean.CellProbe
