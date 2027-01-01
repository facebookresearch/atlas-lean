/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.NumberTheory.ModularForms.StrongMultiplicityOneGamma0

/-! Tests for `MathlibExt.NumberTheory.ModularForms.StrongMultiplicityOneGamma0`. -/

open CongruenceSubgroup ModularFormClass

namespace MathlibExtTest.StrongMultiplicityOneGamma0

-- Two normalized newforms of one level whose coefficients agree at all but finitely many primes
-- are equal as cusp forms; the exceptions may include primes not dividing the level.
example {N : ℕ} [NeZero N] {f g : CuspForm (Gamma0 N) 2} (hf : CuspForm.IsGamma0Newform f)
    (hg : CuspForm.IsGamma0Newform g) (S : Finset ℕ)
    (h : ∀ p : ℕ, p.Prime → p ∉ S → qCoeff f p = qCoeff g p) : f = g :=
  DFunLike.coe_injective (hf.eq_of_finite_qCoeff_prime_ne hg
    (S.finite_toSet.subset fun p hp => by_contra fun hpS => hp.2 (h p hp.1 hpS))).2

-- Normalized newforms of different levels have different coefficients at infinitely many primes.
example {M N : ℕ} [NeZero M] [NeZero N] {f : CuspForm (Gamma0 M) 2} {g : CuspForm (Gamma0 N) 2}
    (hf : CuspForm.IsGamma0Newform f) (hg : CuspForm.IsGamma0Newform g) (hMN : M ≠ N) :
    {p : ℕ | p.Prime ∧ qCoeff f p ≠ qCoeff g p}.Infinite :=
  fun h => hMN (hf.eq_of_finite_qCoeff_prime_ne hg h).1

end MathlibExtTest.StrongMultiplicityOneGamma0
