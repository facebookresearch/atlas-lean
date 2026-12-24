/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Complexity.PolynomialEncoding.ClampedUnary

/-! Regression tests for the clamped unary: a small payload, a payload clamped by the rest, a
noncanonical payload, and bit strings without a complete first frame. -/

open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

-- The payload `[true, true]` is `3`, below the length `4` of the rest.
example : clampedUnary (delimit [true, true] ++ [false, false, false, false]) =
    [false, false, false, true] := by decide

-- The payload `[false, false, true]` is `4`, clamped to the length `1` of the rest.
example : clampedUnary (delimit [false, false, true] ++ [true]) = [false, true] := by decide

-- A payload ending in `false` is read with an implicit final `true`: `[true, false]` is `5`.
example : clampedUnary (delimit [true, false] ++ List.replicate 6 false) =
    List.replicate 5 false ++ [true] := by decide

-- The empty payload is `0`.
example : clampedUnary (delimit [] ++ [true, true]) = [true] := by decide

-- Without a complete first frame the output is the single bit `true`.
example : clampedUnary [] = [true] := by decide
example : clampedUnary [true, false] = [true] := by decide

example : MetaMathlibExt.ComplexityTheory.IsPolyTime clampedUnary := isPolyTime_clampedUnary
