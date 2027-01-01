/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.LeftoverHashStrongExtractor
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-!
# A four-seed strong extractor

Encode a four-bit input as the coefficients of an affine polynomial over the field of order
four. Evaluation at a two-bit seed gives two output bits. The test checks the collision count
for distinct inputs. At three bits of min-entropy, the output-length bound holds with equality
for error `1 / √2`.
-/

namespace CSLibExtTest.TheoryOfComputation.LeftoverHashStrongExtractor

open Cslib.Algorithms.Lean.UniversalHashing
open Cslib.Crypto.LeftoverHash

private def hash (s : Fin 4) (x : Fin 16) : Fin 4 :=
  let a := Fin.ofNat 4 (x.val / 4)
  let b := Fin.ofNat 4 x.val
  -- Multiplication by a root of X² + X + 1 sends 0, 1, 2, 3 to 0, 2, 3, 1.
  let t := ![(0 : Fin 4), 2, 3, 1] a
  b ^^^ (![0, a, t, a ^^^ t] s)

example : IsStrongExtractor (n := 4) (d := 2) (m := 2) (fun x s => hash s x)
    3 (Real.sqrt 2)⁻¹ := by
  apply leftoverHash_isStrongExtractor
  · unfold IsUniversalOn
    decide
  · positivity
  · rw [one_div, inv_inv, Real.sqrt_eq_rpow, Real.logb_rpow (by norm_num) (by norm_num)]
    norm_num

end CSLibExtTest.TheoryOfComputation.LeftoverHashStrongExtractor
