/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EvenLocalMultiplicityInTheGaussianPrimeBiquadraticFamily

import Mathlib

open Classical in
example (q : ℕ) [Fact q.Prime] (hq : q ≠ 2) :
    let g (p : Nat.Primes) : ℕ := by
      letI primeAtGaussianTest : Fact p.val.Prime := ⟨p.prop⟩
      exact 1 + (if IsSquare (-1 : ℚ_[p.val]) then 1 else 0) +
        (if IsSquare (q : ℚ_[p.val]) then 1 else 0) +
        (if IsSquare (-(q : ℚ_[p.val])) then 1 else 0)
    (q = 17 → ∀ p, Even (g p)) ∧ (q = 7 → g ⟨q, Fact.out⟩ = 1) ∧
      (q = 5 → g ⟨2, Nat.prime_two⟩ = 1) ∧
      (q = 3 → g ⟨2, Nat.prime_two⟩ = 1 ∧ g ⟨q, Fact.out⟩ = 1) := by
  intro g
  obtain ⟨d, r, _, h, _⟩ :=
    MetaMathlibExt.even_local_multiplicity_in_the_gaussian_prime_biquadratic_family q hq
  change g ⟨q,Fact.out⟩ = _ at r
  change g ⟨2,Nat.prime_two⟩ = _ at d
  refine ⟨fun e ↦ h.mpr (by omega), ?_, ?_, ?_⟩
  · intro e; rw [r]; simp [e]
  · intro e; rw [d]; simp [e]
  · intro e; rw [d, r]; simp [e]
