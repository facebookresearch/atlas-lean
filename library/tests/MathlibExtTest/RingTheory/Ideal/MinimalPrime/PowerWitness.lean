/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Ideal.MinimalPrime.PowerWitness

/-! # Tests for power witnesses over an ideal -/

variable {R : Type*} [CommRing R] [Nontrivial R]

-- The multiplier avoids the given prime, not just the smaller ideal.
example (I P : Ideal R) [P.IsPrime] (h : I.IsMinimalPrime P) (x : R) (hx : x ∈ P) :
    ∃ s ∉ P, ∃ n : ℕ, 0 < n ∧ s * x ^ n ∈ I := by
  obtain ⟨he, hpos⟩ := MinimalPrimeTest.criterion I P h.le
  obtain ⟨s, hs, n, hn⟩ := he.mp h x hx
  exact ⟨s, hs, n, hpos s x n hs hn, hn⟩

-- A prime is minimal over each positive power of itself, even if it is not minimal over zero.
example (P : Ideal R) [hP : P.IsPrime] (m : ℕ) (hm : m ≠ 0) : (P ^ m).IsMinimalPrime P := by
  apply (MinimalPrimeTest.criterion (P ^ m) P (Ideal.pow_le_self hm)).1.mpr
  intro x hx
  exact ⟨1, hP.one_notMem, m, by simpa using Ideal.pow_mem_pow hx m⟩
