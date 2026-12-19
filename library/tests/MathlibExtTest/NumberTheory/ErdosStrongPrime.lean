/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ErdosStrongPrime

/-!
# Tests for Erdős-strong primes

An Erdős-strong number is prime, so `1` and `4` are not Erdős strong. For a prime `p`, the slice
of the primitive set `{p}` by least prime factor `p` is `{p}` itself, so the defining inequality
holds for that set with equality.
-/

open scoped ENNReal

namespace MathlibExtTest.NumberTheory.ErdosStrongPrime

open MathlibExt.NumberTheory.ErdosStrongPrime

example (p : ℕ) (h : IsErdosStrong p) : p.Prime := by
  simp only [IsErdosStrong] at h
  exact h.1

example : ¬ IsErdosStrong 1 := by
  intro h
  simp only [IsErdosStrong] at h
  exact Nat.not_prime_one h.1

example : ¬ IsErdosStrong 4 := by
  intro h
  simp only [IsErdosStrong] at h
  exact absurd h.1 (fun hp => by
    have h2 := hp.eq_one_or_self_of_dvd 2 (by decide)
    omega)

example (p : ℕ) (hp : p.Prime) :
    let f : Set ℕ → ℝ≥0∞ := fun B => ∑' b : B, ENNReal.ofReal (1 / ((b : ℝ) * Real.log b))
    f {a ∈ ({p} : Set ℕ) | Nat.minFac a = p} ≤ f {p} := by
  intro f
  have hslice : {a ∈ ({p} : Set ℕ) | Nat.minFac a = p} = {p} := by
    ext a
    constructor
    · exact fun h => h.1
    · intro ha
      have ha' : a = p := ha
      subst ha'
      exact ⟨rfl, hp.minFac_eq⟩
  rw [hslice]

end MathlibExtTest.NumberTheory.ErdosStrongPrime
