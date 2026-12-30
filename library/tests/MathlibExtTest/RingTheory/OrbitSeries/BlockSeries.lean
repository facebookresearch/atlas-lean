/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.BlockSeries

open MathlibExt.OrbitSeries
open MathlibExt.GroupTheory.InvariantRingPoincareSeriesKourovka12Problem36Wanted

-- A hyperplane with trivial pointwise stabilizer contributes zero in both slots.
example {p n : ℕ} [Fact p.Prime] {G : Subgroup (GL (Fin (n + 1)) (ZMod p))}
    {W : Plane p (n + 1)} (h : Nat.card (W.stab G) = 1) :
    PoleJet (hilbert (rowPiece G) - hilbert (splitPiece G W)) (n + 1) 0 0 := by
  let _ := Fintype.ofFinite G
  have he : hyperplaneTerm G W.val = 0 := by simp [hyperplaneTerm, ← W.card_stab, h]
  simpa [he] using W.split_jet (G := G) (n + 1) (polynomial_jet p n)
