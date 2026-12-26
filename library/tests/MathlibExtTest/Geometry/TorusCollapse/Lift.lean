/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.TorusCollapse.Lift

/-! # A ball in the quotient is covered by the ball at a chosen lift -/

namespace MathlibExt.Geometry.TorusCollapse

local notation "E(" n ")" => EuclideanSpace ℝ (Fin n)

example {n : ℕ} {M : Type*} [MetricSpace M] (A : Lift n M) (x : E(n)) (m : M)
    {r : ℝ} (hm : m ∈ Metric.ball (A.p x) r) :
    ∃ y, A.p y = m ∧ A.G.distance x y < r := by
  obtain ⟨y, hy, hd⟩ := A.attain x m
  exact ⟨y, hy, by simpa [hd, dist_comm, Metric.mem_ball] using hm⟩

end MathlibExt.Geometry.TorusCollapse
