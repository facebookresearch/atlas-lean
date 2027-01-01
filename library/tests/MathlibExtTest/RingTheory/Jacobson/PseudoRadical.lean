/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Jacobson.PseudoRadical
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Ideal.Lattice
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Span

/-!
# Pseudo-radical checks

1. A field has no nonzero prime ideal, so its pseudo-radical is the whole field.
2. The pseudo-radical of $\mathbb{Z}$ is $0$: a nonzero integer $x$ lies outside the prime ideal
   $(p)$ for a prime $p > |x|$.
-/

open MathlibExt.RingTheory

namespace MathlibExtTest.RingTheory.PseudoRadical

-- 1. A field.
example (K : Type*) [Field K] : pseudoRadical K = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  simp only [pseudoRadical, Submodule.mem_iInf]
  intro p hp hne
  exact absurd ((Ideal.eq_bot_or_top p).resolve_right hp.ne_top) hne

-- 2. The integers.
example : pseudoRadical ℤ = ⊥ := by
  refine eq_bot_iff.2 fun x hx ↦ ?_
  rw [Submodule.mem_bot]
  by_contra hx0
  obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hpp.ne_zero
  have hprime : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime hp0).2 (Nat.prime_iff_prime_int.1 hpp)
  have hne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hp0
  simp only [pseudoRadical, Submodule.mem_iInf] at hx
  have hdvd : (p : ℤ) ∣ x := Ideal.mem_span_singleton.1 (hx _ hprime hne)
  have hle : p ≤ x.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hx0) (Int.ofNat_dvd_left.1 hdvd)
  omega

end MathlibExtTest.RingTheory.PseudoRadical
