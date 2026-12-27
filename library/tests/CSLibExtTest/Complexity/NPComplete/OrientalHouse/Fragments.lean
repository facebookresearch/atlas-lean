/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Fragments

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {B F : Type} (D : Fragments B F) (x : B × Fin 4) (h : ¬D.active x.1) :
    D.closed.across x = x := by
  change D.across x = _
  rw [Fragments.across, dite_eq_right h]
