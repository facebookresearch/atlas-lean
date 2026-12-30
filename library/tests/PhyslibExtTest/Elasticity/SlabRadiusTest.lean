/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Elasticity.SlabRadius
import Mathlib.Tactic.NormNum

/-! # Tests for a slab with negative Poisson's ratio and distinct slab and support moduli -/

namespace SlabRadius

/-- A slab with nonzero Poisson correction and fourth-power scale `16`. -/
private noncomputable def slab : Data :=
  ⟨36, 2, -(1 / 2), 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

example : reaction slab 3 = 6 := by
  rw [(rules slab).1]
  norm_num [slab]

-- The fourth-power balance is 18 r⁴ = 288, with positive solution 2.
example : length slab = 2 := by
  obtain ⟨_, _, _, _, _, balance⟩ := rules slab
  symm
  apply (balance 2 (by norm_num)).mp
  norm_num [slab]

end SlabRadius
