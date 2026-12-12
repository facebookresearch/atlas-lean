/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.ModularSchurNumberFour
import MathlibExt.Combinatorics.Additive.ModularSchurNumberOneClass
import MathlibExt.Combinatorics.Additive.ModularSchurNumberVanishing

/-! # Tests for modular Schur numbers modulo 4 -/

open MetaMathlibExt

-- The singleton obstruction recurs at arity 5, not just at arity 1.
example : modularSchurNumber 4 2 5 = 0 :=
  (modularSchurNumber_eq_zero_iff 4 2 5 (by decide) (by decide) (by decide)).mpr (by decide)

-- The one-color threshold has a special arity-2 case and also covers larger even arities.
example : modularSchurNumber 4 1 2 = 1 ∧ modularSchurNumber 4 1 4 = 1 :=
  ⟨(modularSchurNumber_one_eq_one_iff 2 4 (by decide) (by decide) (by decide)).mpr (Or.inl rfl),
    (modularSchurNumber_one_eq_one_iff 4 4 (by decide) (by decide) (by decide)).mpr
      (Or.inr (by decide))⟩

example : modularSchurNumber 4 2 3 = 1 :=
  (modularSchurNumber_two_mul 2 3 2 (by decide) (by decide) (by decide) (by decide)).1 (by decide)

-- With three colors, the prime-power formula gives the even-arity value independently.
example : modularSchurNumber 4 3 4 = 3 :=
  modularSchurNumber_prime_pow_eq 2 2 3 4 Nat.prime_two (by decide) (by decide) (by decide)
    (by decide)

-- In the odd class {1, 3}, t copies of 3 give sum l + 2*t. Check every such sum
-- at arities 2 and 4, and check the constant tuple in the other class {2}.
example : (∀ t : Fin 3, (2 + 2 * t.val) % 4 ≠ 1 ∧ (2 + 2 * t.val) % 4 ≠ 3) ∧
    (∀ t : Fin 5, (4 + 2 * t.val) % 4 ≠ 1 ∧ (4 + 2 * t.val) % 4 ≠ 3) ∧
    (2 * 2) % 4 ≠ 2 ∧ (4 * 2) % 4 ≠ 2 := by
  decide

-- Client example: the even-arity lower bound already works with two colors.
example : modularSchurNumber 4 2 2 = 3 :=
  ((modularSchurNumber_four 2 2 (by decide) (by decide)).2 (by decide)).2
    ⟨by decide, Or.inr (by decide)⟩
