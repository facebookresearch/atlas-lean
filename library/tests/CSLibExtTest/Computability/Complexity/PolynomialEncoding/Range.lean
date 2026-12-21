/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-! Regression tests for writing variable-length blocks and iterating by a unary count. -/

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

-- Concatenating blocks of lengths 0 through n-1, including the empty run at n = 0.
example {n : List Bool → ℕ} (hn : PolyCount n) :
    IsPolyTime (fun w => (List.range (n w)).flatMap fun i => List.replicate i false) :=
  polyFlatMapRange (f := fun _ i => List.replicate i false) hn (PolyCount.length polyFirstFrame)

-- A quadratic count converted to the canonical binary encoding, including zero.
example {n : List Bool → ℕ} (hn : PolyCount n) :
    IsPolyTime (fun w => bitEncode (n w * (n w + 1))) :=
  (hn.mul (hn.add (PolyCount.const 1))).binary

-- More steps than there are frames is allowed.
example : IsPolyTime fun w => afterFrame^[(firstFrame w).length] (afterFrame w) :=
  polyCountIterate polyAfterFrame length_afterFrame_le (PolyCount.length polyFirstFrame)
    polyAfterFrame

example : afterFrame^[3] (delimit [true]) = [] := by decide
