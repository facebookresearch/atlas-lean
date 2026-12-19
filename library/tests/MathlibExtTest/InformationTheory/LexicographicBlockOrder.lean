/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.LexicographicBlockOrder
public import Mathlib.Data.Fin.VecNotation

/-!
# Tests: lexicographic order on blocks
-/

@[expose] public section

namespace MathlibExt.InformationTheory.ArithmeticCoding.Tests

set_option autoImplicit false

open MathlibExt.InformationTheory.ArithmeticCoding

/--
info: 'MathlibExt.InformationTheory.ArithmeticCoding.blockLex_iff_of_first_ne' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms blockLex_iff_of_first_ne

/-- The block `baba` over the alphabet `a < b`, with `a = 0` and `b = 1`. -/
def baba : Fin 4 → Fin 2 := ![1, 0, 1, 0]

/-- The block `babb` over the alphabet `a < b`, with `a = 0` and `b = 1`. -/
def babb : Fin 4 → Fin 2 := ![1, 0, 1, 1]

/-- The sources' example: `baba < babb`; the blocks first differ at the last index. -/
example : BlockLex baba babb :=
  (blockLex_iff_of_first_ne (i := 3) (by unfold baba babb; decide)
    (by unfold baba babb; decide)).2 (by unfold baba babb; decide)

/-- The order is strict: `babb` is not less than `baba`. -/
example : ¬ BlockLex babb baba := fun h =>
  absurd ((blockLex_iff_of_first_ne (i := 3) (by unfold baba babb; decide)
    (by unfold baba babb; decide)).1 h) (by unfold baba babb; decide)

/-- The first differing letter decides, whatever comes after it. -/
example : BlockLex (![0, 1, 1] : Fin 3 → Fin 2) ![1, 0, 0] :=
  (blockLex_iff_of_first_ne (i := 0) (by decide) (by simp)).2 (by decide)

/-- Length `0`: no block is less than another. -/
example (x y : Fin 0 → ℕ) : ¬ BlockLex x y := fun ⟨i, _⟩ => i.elim0

/-- No block is less than itself. -/
example (x : Fin 3 → ℕ) : ¬ BlockLex x x := lt_irrefl (toLex x)

/-- Any two blocks are comparable, by Mathlib's lexicographic linear order. -/
example (x y : Fin 3 → ℕ) : BlockLex x y ∨ x = y ∨ BlockLex y x :=
  lt_trichotomy (toLex x) (toLex y)

end MathlibExt.InformationTheory.ArithmeticCoding.Tests
