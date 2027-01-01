/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Connectors

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse Connectors

-- A one-seam link reaches the gate in its first step, with no intervening spacer.
example (P : Plan) (a : P.drawing.circuit.expand.Arm) (h : len P a = 1) :
    P.drawing.site (P.drawing.endOf true a) =
      P.drawing.site (P.drawing.endOf false a) + Block.delta (dir P a) := by
  obtain ⟨live, start, finish, _, step, _⟩ := geometry P a
  rw [← finish, h, step 0 live, start]

-- A signal endpoint cannot be a spacer on any link, in either orientation.
example (P : Plan) (a : P.drawing.circuit.expand.Arm) (v : Bool) :
    ¬ ∃ e : P.Edge, ∃ j k, P.GapAt (tile P a 0) e j k ∧ (e.val.a.1 == e.val.b.1) = v := by
  rw [spacers, (geometry P a).2.1]
  rintro ⟨b, j, lo, hi, eq, _⟩
  exact (Connectors.unique P b j lo hi).1 _ eq.symm
