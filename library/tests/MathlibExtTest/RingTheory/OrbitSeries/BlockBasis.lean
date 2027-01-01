/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.BlockBasis

open MathlibExt.OrbitSeries
open MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

-- A one-element stabilizer makes the hyperplane term zero.
example {p n : ℕ} [Fact p.Prime] {W : Plane p n} {G : Subgroup (GL (Fin n) (ZMod p))}
    (h : Nat.card (W.stab G) = 1) : hyperplaneTerm G W.val = 0 := by
  unfold hyperplaneTerm
  simp [← W.card_stab, h]
