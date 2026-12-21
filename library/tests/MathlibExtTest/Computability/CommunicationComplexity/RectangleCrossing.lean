/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Computability.CommunicationComplexity.RectangleCrossing

open MathlibExt.Computability.CommunicationComplexity

-- The empty set of input pairs is a rectangle even when the two types are inhabited.
example (X Y : Type*) : ∃ R : Rectangle X Y, R.points = ∅ := by
  apply (exists_rectangle_iff_crossing ∅).2
  simp

-- Crossing two diagonal points would leave the diagonal.
example : ¬∃ R : Rectangle Bool Bool, R.points = {p | p.1 = p.2} := by
  intro h
  have cross := (exists_rectangle_iff_crossing _).1 h (true, true) rfl (false, false) rfl
  exact Bool.noConfusion cross.1
