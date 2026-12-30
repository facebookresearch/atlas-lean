/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Arithmetic

/-! Tests for unary arithmetic in polynomial time. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- `[true, false, true]` is `5`, read least significant bit first, and `5 % 3 = 2`.
example : [true, false, true].reverse.foldl (fun acc b => (2 * acc + b.toNat) % 3) 0 = 2 := by
  decide

-- Counting seven steps with divisor three gives remainder one and quotient two.
example : (List.replicate 7 ()).foldl (fun st (_ : Unit) => udivStep 3 st) ([], []) =
    (List.replicate 1 (), List.replicate 2 ()) := by
  rw [udivStep_foldl]

example : UPoly fun q : List Unit × List Unit => q.1.length * q.2.length % (q.2.length + 1) :=
  ((upoly_of_unit isPolyTime_prod_fst).mul (upoly_of_unit isPolyTime_prod_snd)).mod
    ((upoly_of_unit isPolyTime_prod_snd).add (upoly_const 1))

example : IsPolyTime fun q : List Unit × List Unit => decide (q.1.length < q.2.length) :=
  isPolyTime_ult (upoly_of_unit isPolyTime_prod_fst) (upoly_of_unit isPolyTime_prod_snd)

-- A binary number capped at a unary bound.
example : UPoly fun q : ℕ × List Unit => min q.1 q.2.length :=
  upoly_min_nat isPolyTime_prod_fst (upoly_of_unit isPolyTime_prod_snd)
