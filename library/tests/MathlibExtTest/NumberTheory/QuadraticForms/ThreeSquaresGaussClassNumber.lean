/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuadraticForms.ThreeSquaresGaussClassNumber

/-!
# Examples of the six cases of Gauss's three-square formula

Each argument has an odd square factor or a power of two, so the counts also depend on the
class-number multiplier or on removing factors of four.
-/

open MetaMathlibExt

-- `36 = 2 ^ 2 * 1 * 3 ^ 2`, at discriminant `-4`.
example : (Nat.threeSquareRepresentationCount 36 : ℤ) = 30 := by
  have h := threeSquareRepresentationCount_eq_kronecker_classNumber 36 2 1 3
    rfl (by decide) squarefree_one (by decide)
  refine (h.1 (by decide) rfl).trans ?_
  decide +kernel

-- `27 = 2 ^ 0 * 3 * 3 ^ 2`, at discriminant `-3`.
example : (Nat.threeSquareRepresentationCount 27 : ℤ) = 32 := by
  have h := threeSquareRepresentationCount_eq_kronecker_classNumber 27 0 3 3
    rfl (by decide) Nat.prime_three.squarefree (by decide)
  refine (h.2.1 (by decide) rfl).trans ?_
  decide +kernel

-- `45 = 2 ^ 0 * 5 * 3 ^ 2`, at discriminant `-20`.
example : (Nat.threeSquareRepresentationCount 45 : ℤ) = 72 := by
  have h := threeSquareRepresentationCount_eq_kronecker_classNumber 45 0 5 3
    rfl (by decide) (show Nat.Prime 5 by decide).squarefree (by decide)
  refine (h.2.2.1 (by decide) rfl (by decide)).trans ?_
  decide +kernel

-- `99 = 2 ^ 0 * 11 * 3 ^ 2`, at discriminant `-11`.
example : (Nat.threeSquareRepresentationCount 99 : ℤ) = 72 := by
  have h := threeSquareRepresentationCount_eq_kronecker_classNumber 99 0 11 3
    rfl (by decide) (show Nat.Prime 11 by decide).squarefree (by decide)
  refine (h.2.2.2.1 (by decide) rfl (by decide)).trans ?_
  decide +kernel

-- `28 = 2 ^ 2 * 7 * 1`, not a sum of three squares.
example : (Nat.threeSquareRepresentationCount 28 : ℤ) = 0 :=
  (threeSquareRepresentationCount_eq_kronecker_classNumber 28 2 7 1
    rfl (by decide) (show Nat.Prime 7 by decide).squarefree (by decide)).2.2.2.2.1
    (by decide) rfl

-- `40 = 2 ^ 3 * 5 * 1`, at discriminant `-40`.
example : (Nat.threeSquareRepresentationCount 40 : ℤ) = 24 := by
  have h := threeSquareRepresentationCount_eq_kronecker_classNumber 40 3 5 1
    rfl (by decide) (show Nat.Prime 5 by decide).squarefree (by decide)
  refine (h.2.2.2.2.2 (by decide)).trans ?_
  decide +kernel
