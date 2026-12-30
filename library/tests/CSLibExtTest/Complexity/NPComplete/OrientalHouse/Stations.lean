/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Stations

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- Lookup at the signal recovers the same connection as lookup at the gate.
example {E : Type} [Finite E] (D : Drawing E) (a : D.circuit.expand.Arm) :
    D.circuit.expand.arm (D.endOf false a) = D.circuit.expand.arm (D.endOf true a) :=
  (D.end_spec false a).2.trans (D.end_spec true a).2.symm
