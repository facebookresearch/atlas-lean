/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.Localization.LocalizedQuotientMaximal
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Tests for localizing a residue field at a different prime

Two localizations of the residue field `ℤ ⧸ (2)` of the integers: at the zero ideal, where every
nonzero integer becomes invertible, and at the maximal ideal `(3)`. Localizing at `(2)` itself does
not give the zero module.
-/

namespace MathlibExtTest.RingTheory.LocalizedQuotientMaximal

/-- The ideal `(2)` of the integers is maximal. -/
instance isMaximal_span_two : (Ideal.span {(2 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_two.irreducible

/-- The ideal `(3)` of the integers is maximal, hence prime. -/
instance isMaximal_span_three : (Ideal.span {(3 : ℤ)}).IsMaximal :=
  PrincipalIdealRing.isMaximal_of_irreducible Int.prime_three.irreducible

/-- Inverting every nonzero integer kills `ℤ ⧸ (2)`: the zero ideal is prime and differs from
`(2)`. -/
example : Subsingleton (LocalizedModule (⊥ : Ideal ℤ).primeCompl (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
  Ideal.subsingleton_localizedModule_quotient_of_ne fun h =>
    two_ne_zero (Ideal.span_singleton_eq_bot.mp h.symm)

/-- Localizing `ℤ ⧸ (2)` at the maximal ideal `(3)` also gives the zero module. -/
example : Subsingleton
    (LocalizedModule (Ideal.span {(3 : ℤ)}).primeCompl (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  refine Ideal.subsingleton_localizedModule_quotient_of_ne fun h => ?_
  have h2 : (2 : ℤ) ∈ Ideal.span {(3 : ℤ)} := h ▸ Ideal.subset_span rfl
  rw [Ideal.mem_span_singleton] at h2
  omega

/-- The hypothesis `p ≠ m` is needed: localizing `ℤ ⧸ (2)` at `(2)` itself does not give the zero
module, since no integer outside `(2)` kills the class of `1`. -/
example : ¬Subsingleton
    (LocalizedModule (Ideal.span {(2 : ℤ)}).primeCompl (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  rw [LocalizedModule.subsingleton_iff]
  intro h
  obtain ⟨r, hr, h0⟩ := h (Ideal.Quotient.mk _ 1)
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, mul_one,
    Ideal.Quotient.eq_zero_iff_mem] at h0
  exact Ideal.mem_primeCompl_iff.mp hr h0

end MathlibExtTest.RingTheory.LocalizedQuotientMaximal
