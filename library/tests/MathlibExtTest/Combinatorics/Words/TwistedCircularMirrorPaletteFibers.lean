/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Words.TwistedCircularMirrorPaletteFibers
public meta import MathlibExt.Combinatorics.Words.TwistedCircularMirrorPaletteFibers

import Mathlib.Tactic
open MirrorPalette Equiv

private def a := Equiv.swap (0 : Fin 3) 1
private def b := Equiv.swap (1 : Fin 3) 2
example : (a*b) (0 : Fin 3) ≠ (b*a) 0 := by decide
example : ((b*a)^3) (0 : Fin 3) = 0 := by decide
example : ¬menu 3 id (fun _ : Unit => 0) a b (fun _ _ _ => True) () 0 := by
  intro h
  have e := h.2.2.2.2 rfl
  have ne : mate a b 0 (0 : Fin 3) ≠ 0 := by decide
  exact ne e
