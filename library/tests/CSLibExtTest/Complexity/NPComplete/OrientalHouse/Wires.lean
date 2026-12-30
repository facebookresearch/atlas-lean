/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Wires

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Net.Ports

-- The arrow at the first corner is explained by departure at the far end,
-- not by the turn at the corner itself.
example {A B : Type} [DecidableEq A] {N : Net A} {i : OrientalHouseInstance}
    {P : N.Ports i B} (q : Site P) : Explains P.base q.t.a :=
  q.explains P.base P.base.injective (fun _ _ => rfl) (.inr (.inl rfl))
