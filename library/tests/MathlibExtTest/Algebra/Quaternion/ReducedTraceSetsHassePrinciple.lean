/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Quaternion.ReducedTraceSetsHassePrinciple

/-! # Tests for the Hasse principle for the reduced-trace sets -/

public section

namespace MathlibExtTest.Algebra.Quaternion.ReducedTraceSetsHassePrinciple

open QuaternionAlgebra

-- A rational number in $S_{2,3}(\mathbb{Q}_p)$ for every prime $p$ lies in $S_{2,3}$.
example (s : ℚ) (h : ∀ (p : ℕ) [Fact p.Prime],
    (s : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] ((2 : ℚ) : ℚ_[p]) ((3 : ℚ) : ℚ_[p])) :
    s ∈ reducedTraceSet ℚ 2 3 := by
  rw [Rat.reducedTraceSet_eq_setOf_forall_padic (by norm_num) (by norm_num) (Or.inl (by norm_num))]
  exact h

-- Conversely, $2 \in S_{5,7}$, so $2 \in S_{5,7}(\mathbb{Q}_p)$ for every prime $p$.
example : ∀ (p : ℕ) [Fact p.Prime],
    ((2 : ℚ) : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] ((5 : ℚ) : ℚ_[p]) ((7 : ℚ) : ℚ_[p]) := by
  have h := two_mem_reducedTraceSet (5 : ℚ) 7
  rwa [Rat.reducedTraceSet_eq_setOf_forall_padic (by norm_num) (by norm_num)
    (Or.inl (by norm_num))] at h

-- One positive parameter suffices: here $a = -1 < 0 < 2 = b$.
example : reducedTraceSet ℚ (-1) 2 =
    {s : ℚ | ∀ (p : ℕ) [Fact p.Prime],
      (s : ℚ_[p]) ∈ reducedTraceSet ℚ_[p] ((-1 : ℚ) : ℚ_[p]) ((2 : ℚ) : ℚ_[p])} :=
  Rat.reducedTraceSet_eq_setOf_forall_padic (by norm_num) (by norm_num) (Or.inr (by norm_num))

end MathlibExtTest.Algebra.Quaternion.ReducedTraceSetsHassePrinciple
