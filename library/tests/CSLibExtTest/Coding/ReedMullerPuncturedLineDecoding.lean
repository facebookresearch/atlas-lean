/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.ReedMullerPuncturedLineDecoding
import Mathlib.Algebra.Field.ZMod

/-! Over the two-element field the punctured line has one parameter, even in dimension zero. -/

open Cslib.CodingTheory.ReedMuller

example (w : (Fin 0 → ZMod 2) → ZMod 2) (x v : Fin 0 → ZMod 2) :
    (Lagrange.interpolate (Finset.univ.erase 0) id (fun t : ZMod 2 ↦ w (x + t • v))).eval 1 =
      w (x + (1 : ZMod 2) • v) :=
  ((localDecodingFromPuncturedLines (F := ZMod 2) 0 0 (by decide)).2.1 w x v).2.1 1 one_ne_zero
