/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Unfold

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The optional cut leaf does not change the order of the marked contacts.
example (h : (2 : ℕ) ≤ 6) (j : Fin 4) :
    let c := (Core.sewing 2 true).seams.contour
    Orbit.ToMark c (Core.stop h true) (j, true) (c (Core.mark h true j)) :=
  Core.first_return h true (by decide) j false
