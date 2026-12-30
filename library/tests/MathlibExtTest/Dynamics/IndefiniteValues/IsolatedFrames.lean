/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.IsolatedFrames

/-! # A singleton orbit closure cannot support this family -/

namespace MathlibExt.Dynamics.IndefiniteValues

example {Y : Set M3} (hm : MinimalFamily Flow Y) (hr : Represented Y)
    {y A : M3} (hy : y ∈ Y) (hd : y.det ≠ 0) (hn : NoNull y) (hi : IndependentImage A)
    (hY : ∀ x ∈ Y, gram x ∈ hull A) : hull A ≠ {gram y} := by
  intro he
  apply not_isolated hm hr hy hd hn hi hY
  exact Filter.Eventually.of_forall fun X hx => by simpa [he] using hx

end MathlibExt.Dynamics.IndefiniteValues
