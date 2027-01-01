/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Complexity.NPComplete.RectilinearTravelingSalesmanHardness.Polynomial

/-! # Writing an offset patch, unary radius blocks and truncated differences -/

open MetaMathlibExt.Complexity.NPComplete.RectilinearTravelingSalesman
open MetaMathlibExt.ComplexityTheory MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open FrameLoop Emit

example (p : Patch) :
    IsPolyTime fun w => bitEncode (cloud (draw false 0 (firstFrame w).length p ++
      draw true 0 (firstFrame w).length p)) := by
  have h := PolyCount.length polyFirstFrame
  exact ((write_draw (.const 0) h false p).append (write_draw (.const 0) h true p)).encode

example : PolyCount fun w => 10 - (afterFrame w).length :=
  subtract (.const 10) (.length polyAfterFrame)

example : block true ⟨(-5, 3), 2⟩ = [false, false] := by decide

example : block false ⟨(-5, 3), 2⟩ =
    delimit (bitEncode (((0, 10), (6, 0)) : (ℕ × ℕ) × ℕ × ℕ)) := rfl
