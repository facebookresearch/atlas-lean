/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OrientalHouse.ExteriorTransfer

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse ExteriorTransfer

example : spacer.bond (-1, 0) (0, 0) ∧ spacer.bond (0, 0) (0, 1) := by
  unfold spacer
  decide

-- The unary gate's central track returns to its own mark.
example :
    let S := piece .north (some false)
    let K := {p : Point // p ∈ (pairs .north (some false)).map Prod.fst}
    ∃ (port : K → S.White × Fin 4) (k : K), (port k).1.val = (0, -260) ∧
      Orbit.ToMark S.seams.contour port k (S.seams.contour (port k)) := by
  obtain ⟨-, port, pos, -, path⟩ := closed .north (some false)
  let k : {p : Point // p ∈ (pairs .north (some false)).map Prod.fst} := ⟨(0, -260), by decide⟩
  exact ⟨port, k, (pos k).1, path k k (by unfold k; decide)⟩
