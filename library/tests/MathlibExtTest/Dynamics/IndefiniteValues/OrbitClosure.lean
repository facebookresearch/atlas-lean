/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.IndefiniteValues.OrbitClosure

/-! # Integral orbit membership -/

namespace MathlibExt.Dynamics.IndefiniteValues

example (A : M3) : A ∈ hull A := subset_closure ⟨1, change_one, pull_one _⟩

example (A : M3) (r s : ℤ) (h : A.IsSymm) :
    (pull A (liftPlane 1 0 0 1 r s)).det = A.det := by
  have ha : A ∈ hull A := subset_closure ⟨1, change_one, pull_one _⟩
  exact (hull_invariants h (hull_change ha (change_liftPlane (by decide) r s))).2

end MathlibExt.Dynamics.IndefiniteValues
