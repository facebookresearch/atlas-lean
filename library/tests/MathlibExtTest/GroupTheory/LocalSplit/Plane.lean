/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GroupTheory.LocalSplit.Plane

open LocalSplit

example : plus * alt ≠ alt ∧ minus * alt ≠ alt := by
  have h : ¬ (plus * alt = alt ∨ minus * alt = alt) := fun he =>
    alt_ne_zero (corner_zero alt_idem he ⟨1, 1, by rw [one_mul, mul_one]⟩)
  exact not_or.mp h
