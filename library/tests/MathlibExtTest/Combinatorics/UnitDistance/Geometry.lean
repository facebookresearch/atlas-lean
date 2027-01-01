/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.UnitDistance.Geometry

/-!
# Empty and nonempty sum chains
-/

open NumberField UnitDistanceConstruction.Internal

example (k : ℕ) : sumChain (∅ : Finset (𝓞 ℚ)) k = {0} := by
  induction k with
  | zero => rfl
  | succ k ih =>
    ext x
    simp [mem_sumChain_succ, ih, eq_comm]

example (a : 𝓞 ℚ) : a + a ∈ sumChain ({a} : Finset (𝓞 ℚ)) 2 := by
  exact add_mem_sumChain_succ (subset_sumChain_one _ (by simp)) (by simp)
