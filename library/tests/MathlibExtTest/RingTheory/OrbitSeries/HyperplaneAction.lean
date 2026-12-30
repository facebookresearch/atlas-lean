/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.OrbitSeries.HyperplaneAction

open MathlibExt.OrbitSeries

variable {p n : ℕ} [Fact p.Prime] {W : Plane p n} {G : Subgroup (GL (Fin n) (ZMod p))}

-- The axis detects exactly the scalar multiplier, even for a nonzero translation.
example (D : W.Grid G) (z : D.scales × D.space) :
    W.normal ((D.rows z).val.val.val.mulVec D.axis) = z.1.val.val := by
  rw [D.action, D.level, one_smul, map_add, map_add, map_smul, D.level,
    W.mem_iff.mp (D.tangent z.2.property), smul_eq_mul, mul_one, add_zero]
  ring

-- Multiplying a representative by a stabilizer element does not change the block.
example (i : W.Block G) (h : W.stab G) : W.block (W.rep i * h.val) = i :=
  W.block_reindex i h
