/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.SteinerRatio.Branches

namespace MathlibExt.Geometry.SteinerRatio

example {V : Finset Plane} {L : ℝ} {p : Plane} {a b c d : Branch}
    (h : Hub V L p (.fork p a b) c d) (hl : Lower V L) : p ∈ V := by
  by_contra hn
  exact h.separated hl hn rfl

example {V : Finset Plane} {L : ℝ} {p q : Plane} {a b c d : Branch}
    (h : Hub V L p (.fork q a b) c d) : Hub V L q a b (.fork p c d) :=
  h.reroot

example (p : Plane) : (Branch.tip p).outside p false 0 := by
  simp [Branch.outside, Branch.leaves]

end MathlibExt.Geometry.SteinerRatio
