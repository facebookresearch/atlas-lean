/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.OrientalHouse.Endpoints

open MetaMathlibExt.Complexity.NPComplete.OrientalHouse

example {E : Type} [DecidableEq E] (D : Drawing E) (v : E × Bool → Bool) (x : E × Bool)
    (g : D.gate (D.point x)) (valid : ∀ y, D.circuit.Rule v y) :
    ∃! y, D.point y = D.point x ∧ v y = true := by
  have h := (D.point_iff v x).mpr (fun y _ => valid y)
  simpa only [Drawing.AtPoint, g, ite_true] using h
