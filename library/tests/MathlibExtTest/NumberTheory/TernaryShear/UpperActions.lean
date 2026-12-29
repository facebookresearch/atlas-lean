/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TernaryShear.UpperActions

/-! # Shears preserving a lattice with a gap -/

open MathlibExt.NumberTheory.TernaryShear

example {ε t : ℝ} {y : Mat} (he : 0 < ε) (hu : IsUnit y.det) (hg : Gap ε (form y))
    (hp : Preserves y (U t)) : t = 0 := by
  have ha : Upper (U t) := ⟨rfl, rfl, rfl, rfl, one_mul 1⟩
  exact ha.zero_of_one hp he hu hg rfl
