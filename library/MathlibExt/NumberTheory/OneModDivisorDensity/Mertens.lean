/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import MathlibExt.NumberTheory.PrimeCounting.CalzadoTotientsFifthToHalf

/-!
# Bounded error in the reciprocal prime sum

The difference between the reciprocal prime sum and the iterated logarithm converges, so its
absolute value is bounded on the natural numbers.
-/

open Finset Real
open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto

namespace MathlibExt.NumberTheory.OneModDivisorDensity

/-- **Bounded error in the reciprocal prime sum.** There is an absolute constant $C$ such that
for every integer $N\ge2$, the sum of $1/p$ over primes $p\le N$ differs from $\log\log N$
by at most $C$. -/
public theorem prime_reciprocal_sum_bounded_error : ∃ C : ℝ, ∀ N : ℕ, 2 ≤ N →
    |(∑ p ∈ N.primesLE, (p : ℝ)⁻¹) - log (log N)| ≤ C := by
  obtain ⟨L, hL⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  obtain ⟨C, hC⟩ := hL.abs.bddAbove_range
  exact ⟨C, fun N _ ↦ by simpa only [one_div] using hC ⟨N, rfl⟩⟩

end MathlibExt.NumberTheory.OneModDivisorDensity
