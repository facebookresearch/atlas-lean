/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import MathlibExt.NumberTheory.ArithmeticFunction.SquareTriangularAdditiveUniquenessPair

/-!
# Tests for squares and triangular numbers as an additive uniqueness pair

The natural inclusion into the complex numbers satisfies both hypotheses, so they are consistent,
and the theorem determines every value of a function that satisfies them.
-/

open ArithmeticFunction MetaMathlibExt

-- The natural inclusion meets both hypotheses, and the theorem returns it, the value at zero
-- included.
example : ∀ n : ℕ, (ArithmeticFunction.id : ArithmeticFunction ℂ) n = n :=
  multiplicative_sq_triangular_additive_eq_id _ isMultiplicative_id.natCast
    (fun u v _ _ ↦ Nat.cast_add (u ^ 2) (v * (v + 1) / 2))

-- A function satisfying the hypotheses takes the value `2026` at `2026 = 2 · 1013`.
example (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
    (hadd : ∀ u v : ℕ, 0 < u → 0 < v →
      f (u ^ 2 + v * (v + 1) / 2) = f (u ^ 2) + f (v * (v + 1) / 2)) :
    f 2026 = 2026 := by
  simpa using multiplicative_sq_triangular_additive_eq_id f hf hadd 2026
