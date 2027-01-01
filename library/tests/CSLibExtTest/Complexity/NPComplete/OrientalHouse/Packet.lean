/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Packet

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {B F K : Type} {D : Fragments B F} {s : K → B × Fin 4} {t : K → K} {i : F}
    (P : D.Packet s t i) (a) : D.across (s (P.key a)) = s (P.key a) := by
  rw [← P.place, D.lift_eq, P.free]
