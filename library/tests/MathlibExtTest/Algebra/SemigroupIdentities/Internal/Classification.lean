/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.SemigroupIdentities.Internal.Classification

/-!
# Accepted and rejected inputs of the checkers for multiplication tables

Tables are written with entries counted from `0`.
-/

namespace MathlibExtTest.Algebra.SemigroupIdentities.Internal.Classification

open MathlibExt.Algebra.SemigroupIdentities.Internal

/-- Two left zeros and a unit. -/
def leftZeros : ℕ := tableCode [[0, 0, 0], [1, 1, 1], [0, 1, 2]]

/-- The matrix units `e₁₁`, `e₁₂` and `e₂₂` with a zero and a unit. -/
def triangular : ℕ := tableCode
  [[0, 0, 0, 0, 0], [0, 1, 2, 0, 1], [0, 0, 0, 2, 2], [0, 0, 0, 3, 3], [0, 1, 2, 3, 4]]

/-- The Brandt semigroup of order five. -/
def brandt : ℕ := tableCode
  [[0, 0, 0, 0, 0], [0, 0, 0, 1, 2], [0, 1, 2, 0, 0], [0, 0, 0, 3, 4], [0, 3, 4, 0, 0]]

/-! ### Bounded quantifiers

They agree with the functions of the core library. -/

example (p : ℕ → Bool) (n : ℕ) : allN p n = Nat.all n fun i _ => p (i + 1) := by
  induction n with
  | zero => rw [Nat.all_zero]; rfl
  | succ n ih => rw [Nat.all_succ, ← ih, Bool.and_comm]; rfl

example (p : ℕ → Bool) (n : ℕ) : anyN p n = Nat.any n fun i _ => p (i + 1) := by
  induction n with
  | zero => rw [Nat.any_zero]; rfl
  | succ n ih =>
    have e : anyN p (n + 1) = !(!p (n + 1) && allN (fun i => !p i) n) := rfl
    rw [Nat.any_succ, ← ih, e, Bool.not_and, Bool.not_not, Bool.or_comm]
    rfl

/-! ### Entries -/

example : look leftZeros 2 1 = 2 := by decide +kernel
example : look leftZeros 3 2 = 2 := by decide +kernel
example : look leftZeros 1 4 = 0 := by decide +kernel
example : look (upd 0 2 3 4) 2 3 = 4 := by decide +kernel
example : look (upd 0 2 3 4) 3 2 = 0 := by decide +kernel
example : fullB 3 leftZeros = true := by decide +kernel
example : fullB 4 leftZeros = false := by decide +kernel
example : oppositeB 3 leftZeros (tableCode [[0, 1, 0], [0, 1, 1], [0, 1, 2]]) = true := by
  decide +kernel
example : oppositeB 3 leftZeros leftZeros = false := by decide +kernel

/-! ### Criteria -/

-- Factors commute in commutative semigroups, but not between two left zeros and a unit.
example : permB (look (tableCode [[0, 0], [0, 1]])) 2 = true := by decide +kernel
example : permB (look leftZeros) 3 = false := by decide +kernel

-- The law `x y x = x x y` holds for two left zeros with a unit, but not for the opposite semigroup.
example : gatherB (look leftZeros) 3 true 1 0 = true := by decide +kernel
example : gatherB (fun a b => look leftZeros b a) 3 true 1 0 = false := by decide +kernel
-- The exponents have to be the right ones.
example : gatherB (look triangular) 5 true 1 0 = false := by decide +kernel

-- The Brandt semigroup meets none of the criteria with these witnesses.
example : permB (look brandt) 5 = false := by decide +kernel
example : gatherB (look brandt) 5 true 2 1 = false := by decide +kernel
example : endB (look brandt) 5 2 1 0 0 0 = false := by decide +kernel
example : linkB (look brandt) 5 false = false := by decide +kernel
example : cutB (look brandt) 5 false 2 1 0 0 0 = false := by decide +kernel

/-! ### The checker -/

-- The complete table of the semigroup with two elements in which all products are `0` is removed by
-- a step of kind `3`, the test `permB`.
example : run 2 (cells 2) (critB 2 [] []) [(3, 0, 0, 0)] [tableCode [[0, 0], [0, 0]]] = true := by
  decide +kernel

-- Tables may not be left on the stack, and there may be no steps left.
example : run 2 (cells 2) (critB 2 [] []) [] [tableCode [[0, 0], [0, 0]]] = false := by
  decide +kernel
example : run 2 (cells 2) (critB 2 [] []) [(3, 0, 0, 0)] [] = false := by decide +kernel

-- The criterion of kind `3` requires a complete table.
example : run 2 (cells 2) (critB 2 [] []) [(3, 0, 0, 0)] [0] = false := by decide +kernel

-- The table with `0 0 = 1` and `0 1 = 0`, `1 0 = 1` is refuted by the elements `0`, `0`, `0`.
example : run 2 (cells 2) (critB 2 [] []) [(0, 1, 1, 1)] [tableCode [[1, 0], [1, 0]]] = true := by
  decide +kernel
-- An associative table is not refuted.
example : run 2 (cells 2) (critB 2 [] []) [(0, 1, 1, 1)] [tableCode [[0, 0], [0, 0]]] = false := by
  decide +kernel

-- The digits of `80` exchange the two elements, and those of `136` fix them. The exchange gives a
-- smaller table if all products are `1`, but not if all products are `0`.
example : run 2 (cells 2) (critB 2 [] []) [(2, 80, 80, 0)] [tableCode [[1, 1], [1, 1]]] = true := by
  decide +kernel
example : run 2 (cells 2) (critB 2 [] []) [(2, 80, 80, 0)] [tableCode [[0, 0], [0, 0]]] =
    false := by
  decide +kernel
-- A numbering that changes nothing gives no smaller table.
example : run 2 (cells 2) (critB 2 [] []) [(2, 136, 136, 0)] [tableCode [[1, 1], [1, 1]]] =
    false := by
  decide +kernel
-- The two numbers have to describe inverse permutations.
example : run 2 (cells 2) (critB 2 [] []) [(2, 80, 136, 0)] [tableCode [[1, 1], [1, 1]]] =
    false := by
  decide +kernel
-- The opposite semigroup of two right zeros has the smaller table of two left zeros.
example : run 2 (cells 2) (critB 2 [] []) [(2, 136, 136, 1)] [tableCode [[0, 1], [0, 1]]] =
    true := by
  decide +kernel
example : run 2 (cells 2) (critB 2 [] []) [(2, 136, 136, 0)] [tableCode [[0, 1], [0, 1]]] =
    false := by
  decide +kernel

-- A known entry is not split again.
example : run 2 (cells 2) (critB 2 [] []) [(1, 1, 1, 0)] [tableCode [[0, 0], [0, 0]]] = false := by
  decide +kernel

-- The Brandt semigroup is accepted as an explicit table, and rejected without one.
example : critB 5 [brandt] [] 20 brandt 0 0 0 = true := by decide +kernel
example : critB 5 [] [] 20 brandt 0 0 0 = false := by decide +kernel
example : critB 5 [] [brandt] 21 brandt 0 0 0 = true := by decide +kernel
example : critB 5 [] [] 21 brandt 0 0 0 = false := by decide +kernel

end MathlibExtTest.Algebra.SemigroupIdentities.Internal.Classification
