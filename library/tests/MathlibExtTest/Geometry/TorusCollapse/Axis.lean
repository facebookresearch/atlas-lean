/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Axis

/-! # All translates of a fixed section value have the same height -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

example {l ε t : ℝ} {n : ℕ} (A : Axis n l ε) (ht : t ∈ Set.Icc 0 l)
    (k : Fin n → ℤ) : A.H (A.σ t + shift k) = t := (A.invariant _ _).trans (A.level ht)

end MathlibExt.Geometry.TorusCollapse
