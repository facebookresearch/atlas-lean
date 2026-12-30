/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.BinaryBranchShift.ImageMotion

/-! An identity image retains its exact rigid subgroup. Test uniform
confinement also on an arbitrary automorphism of the root stabilizer. -/

open MathlibExt.GroupTheory.BinaryBranchShift

example (v : List Bool) : region (1 : MulAut branch) v = rigid branch v := by
  ext x
  rw [mem_region]
  rfl

example (s : MulAut fixers) : ∃ d : ℕ, ∀ v : List Bool, d ≤ v.length →
    ∃ w : List Bool, w.length = 2 ∧ region s v ≤ rigid fixers w := confine s 2
