/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Algebra.RowInitial.Offsets

open RowInitial

-- No offsets can satisfy both directions of a strict two-cycle.
example (σ : Equiv.Perm Bool) (hσ : σ ≠ 1) :
    ∑ i, (if i = σ i then 2 else 1 : ℕ) < ∑ _i : Bool, (2 : ℕ) := by
  let p (i j : Bool) : ℕ := if i = j then 2 else 1
  suffices ∑ i, p i (σ i) < ∑ i, p i i by simpa [p]
  apply perm_sum_lt p _ σ hσ (by intro i; unfold p; split <;> decide)
  rintro s ⟨i, hi⟩ u hs
  obtain ⟨j, hj, hji, _, hu⟩ := hs i hi
  obtain ⟨k, _, hkj, _, hv⟩ := hs j hj
  have : k = i := by cases i <;> cases j <;> cases k <;> simp_all
  subst k
  simp [p, hji, hji.symm] at hu hv
  omega
