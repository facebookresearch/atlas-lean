/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.DiscreteValuationRing.TFAE
public import Mathlib.RingTheory.Ideal.Cotangent
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.Algebra.Module.SpanRank
import MathlibExt.RingTheory.RegularLocalRing.IsDomain

/-!
# Regular local rings modulo an element of the maximal ideal outside its square

If `A` is a regular local ring and `h` lies in the maximal ideal but not in its square, then
`A ⧸ (h)` is a domain (`IsRegularLocalRing.isDomain_quotient_span_singleton_of_notMem_sq`), and a
discrete valuation ring when `A` has dimension two
(`IsRegularLocalRing.isDiscreteValuationRing_quotient_span_singleton_of_notMem_sq`). A regular
local ring is a domain, so `h` lies in no minimal prime, and the quotient is again a regular local
ring, whose maximal ideal needs one generator less
(`IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem`). In
dimension two its maximal ideal is principal and nonzero, so it is a discrete valuation ring.

## References

* [H. Matsumura, *Commutative Ring Theory* (Theorem 14.2)][matsumura1987commutativeRingTheory]
  (not read; unverified), for the regularity of the quotient.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*
  (Proposition 9.2)][atiyah2018introductionCommutativeAlgebra] (not read; unverified), for discrete
  valuation rings among the Noetherian local domains of dimension one.
-/

@[expose] public section

open IsLocalRing

namespace IsRegularLocalRing

variable {A : Type*} [CommRing A] [IsRegularLocalRing A] {h : A}

private theorem isLocalRing_quotient (hm : h ∈ maximalIdeal A) :
    IsLocalRing (A ⧸ Ideal.span {h}) := by
  have htop : Ideal.span {h} ≠ ⊤ := fun ht ↦ (maximalIdeal.isMaximal A).ne_top
    (top_le_iff.mp (ht ▸ (Ideal.span_singleton_le_iff_mem _).mpr hm))
  have : Nontrivial (A ⧸ Ideal.span {h}) := Ideal.Quotient.nontrivial_iff.mpr htop
  exact .of_surjective' (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective

private theorem quotient_regular (hm : h ∈ maximalIdeal A) (hsq : h ∉ maximalIdeal A ^ 2)
    [IsLocalRing (A ⧸ Ideal.span {h})] :
    IsRegularLocalRing (A ⧸ Ideal.span {h}) ∧
      (maximalIdeal (A ⧸ Ideal.span {h})).spanFinrank + 1 = (maximalIdeal A).spanFinrank := by
  have := IsRegularLocalRing.isDomain A
  have hmin : ∀ p ∈ minimalPrimes A, h ∉ p := by
    rw [IsDomain.minimalPrimes_eq_singleton_bot]
    rintro _ rfl hz
    exact hsq ((Ideal.mem_bot.mp hz) ▸ (maximalIdeal A ^ 2).zero_mem)
  exact IsRegularLocalRing.quotient_span_singleton_of_notMem_sq_of_forall_minimalPrimes_notMem A hm
    hsq hmin

/-- A regular local ring modulo an element of its maximal ideal outside the square of the maximal
ideal is a domain. -/
theorem isDomain_quotient_span_singleton_of_notMem_sq (hm : h ∈ maximalIdeal A)
    (hsq : h ∉ maximalIdeal A ^ 2) :
    IsDomain (A ⧸ Ideal.span {h}) := by
  have := isLocalRing_quotient hm
  have := (quotient_regular hm hsq).1
  exact IsRegularLocalRing.isDomain _

/-- A two-dimensional regular local ring modulo an element of its maximal ideal outside the square
of the maximal ideal is a discrete valuation ring. The quotient is a domain by
`isDomain_quotient_span_singleton_of_notMem_sq`.

Sources:
- [H. Matsumura, *Commutative Ring Theory* (Theorem 14.2)][matsumura1987commutativeRingTheory]
  (not read; unverified), for the regularity of the quotient.
- [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*
  (Proposition 9.2)][atiyah2018introductionCommutativeAlgebra] (not read; unverified), for discrete
  valuation rings among the Noetherian local domains of dimension one. -/
theorem isDiscreteValuationRing_quotient_span_singleton_of_notMem_sq (hA : ringKrullDim A = 2)
    (hm : h ∈ maximalIdeal A) (hsq : h ∉ maximalIdeal A ^ 2) [IsDomain (A ⧸ Ideal.span {h})] :
    IsDiscreteValuationRing (A ⧸ Ideal.span {h}) := by
  have := isLocalRing_quotient hm
  have hrank := (quotient_regular hm hsq).2
  have h2 : (maximalIdeal A).spanFinrank = 2 := by
    have hd := IsRegularLocalRing.spanFinrank_maximalIdeal (R := A)
    rw [hA] at hd
    exact_mod_cast hd
  have h1 : (maximalIdeal (A ⧸ Ideal.span {h})).spanFinrank = 1 := by omega
  obtain ⟨hprin, hne⟩ := (Submodule.spanFinrank_eq_one_iff _).mp h1
  have hnf : ¬ IsField (A ⧸ Ideal.span {h}) := fun hf ↦ hne (isField_iff_maximalIdeal_eq.mp hf)
  exact ((IsDiscreteValuationRing.TFAE _ hnf).out 5 1).mp hprin

end IsRegularLocalRing
