/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Geometry.Steinhaus.FiniteNets

namespace MathlibExt.Geometry.Steinhaus

example : ∃ x ∈ rationalGrid, ∃ m : ℕ, 0 < m ∧ ∀ z : ℤ × ℤ,
    x + m * grid z ∈ lattice 0 1 ∧ Feasible {x + m * grid z} := by
  have hs := feasible_subsingleton Set.subsingleton_empty (Set.empty_subset _)
  simpa using hs.extend (zero_mem _) (one_mem _) (by simp) (by simp)

example : ¬ Feasible {0, 1} := by
  intro h
  exact zero_ne_one (h.eq_of_integer (x := 0) (y := 1) (by simp) (by simp) 1 (by simp))

end MathlibExt.Geometry.Steinhaus
