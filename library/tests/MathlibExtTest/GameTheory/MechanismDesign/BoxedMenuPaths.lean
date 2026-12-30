/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BoxedMenuPaths
import Mathlib.Tactic

open MathlibExt.GameTheory.BoxedMenuPaths

example : ¬∃ p, Fits (fun _ _ : Bool => 0) (fun i => if i then 3 else 0)
    (fun i => if i then 3 else 0) 1 p := by
  rintro ⟨p, h⟩; have x := h.1 false; have y := h.1 true; have z := h.2 false true
  simp only [Set.mem_Icc, ite_true, Bool.false_eq_true, ite_false] at x y z; linarith
