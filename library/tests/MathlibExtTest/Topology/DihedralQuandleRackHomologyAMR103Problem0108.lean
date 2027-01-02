/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.DihedralQuandleRackHomologyAMR103Problem0108

namespace MathlibExtTest.Topology.DihedralQuandleRackHomologyAMR103Problem0108

open MathlibExt.Topology.DihedralQuandleRackHomologyAMR103Problem0108Wanted

example : ∃ x : rackH3 3, x ≠ 0 ∧ (3 : ℕ) • x = 0 := by
  obtain ⟨e⟩ := fennRourkeSandersonConjecture_holds 3 (by decide) (by decide)
  refine ⟨e.symm (0, 1), ?_, ?_⟩
  · intro h
    have he : ((0, 1) : ℤ × ZMod 3) = 0 := by simpa using congrArg e h
    exact (by decide : ((0, 1) : ℤ × ZMod 3) ≠ 0) he
  · apply e.injective
    rw [map_nsmul, e.apply_symm_apply, map_zero]
    decide

example : Nonempty (rackH3 5 ≃+ ℤ × ZMod 5) :=
  fennRourkeSandersonConjecture_holds 5 (by decide) (by decide)

end MathlibExtTest.Topology.DihedralQuandleRackHomologyAMR103Problem0108
