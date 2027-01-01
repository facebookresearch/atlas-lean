/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Weld

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

-- The cut is outside the variable dominoes and is the reference return edge.
example {A B : Type} [DecidableEq A] [DecidableEq B] {N : Net A}
    {i : OrientalHouseInstance} (D : N.Embedding B i) :
    D.ports.Fixed D.ports.finish ∧ D.ports.base D.ports.finish = D.ports.start :=
  ⟨fun j => (D.ports.outside j).2.2.1, D.ports.close⟩
