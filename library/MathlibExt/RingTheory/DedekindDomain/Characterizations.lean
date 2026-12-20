/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.DedekindDomain.Ideal.Basic
public import Mathlib.RingTheory.FractionalIdeal.Inverse
public import Mathlib.RingTheory.FractionalIdeal.Operations

/-!
# Dedekind domains: contain-is-divide and principal-product characterizations

ATLAS `NumberTheoryI`, Theorem 3.23, conditions (1), (5), and a corrected
nonvacuous form of (6): a domain `A` is Dedekind if and only if it is
noetherian with "to contain is to divide" for ideals, and if and only if
every nonzero ideal has a principal nonzero product with a suitable ideal.

The recorded target states (6) as `∀ I, ∃ J, (I * J).IsPrincipal`, which
is vacuous: `J = ⊥` makes the product principal for every `I`. The v1
formalization adds `I ≠ ⊥` and `I * J ≠ ⊥`. This module proves that
corrected, stronger criterion, rather than (6) as recorded without those
qualifiers.
Conditions (2) and (3) of Theorem 3.23 are already Mathlib iffs
(`IsDedekindDomainDvr` / `IsDedekindDomainInv`), condition (4) (prime
factorization of ideals) is not claimed here -- in v1 its
prime-factorization-implies-Dedekind direction is unproved in v1 --
and conditions (7) and (8) (quotients are principal ideal rings,
two-generator ideals) are not ported in this slice.
-/

@[expose] public section

open FractionalIdeal

open scoped nonZeroDivisors

variable {A : Type*} [CommRing A] [IsDomain A]

/-- Let `A` be an integral domain. If `J * K = (x)` for ideals `J`, `K` of `A` and a nonzero
`x : A`, then `J` is a unit as a fractional ideal of `A` in `FractionRing A`. -/
private lemma isUnit_coeIdeal_of_mul_eq_span_singleton {J K : Ideal A} {x : A} (hx : x ≠ 0)
    (h : J * K = Ideal.span {x}) : IsUnit (J : FractionalIdeal A⁰ (FractionRing A)) := by
  apply isUnit_of_mul_isUnit_left (y := (K : FractionalIdeal A⁰ (FractionRing A)))
  rw [← FractionalIdeal.coeIdeal_mul, h]
  exact (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing A)).mp
    (FractionalIdeal.coeIdeal_span_singleton_mul_inv (FractionRing A) hx)

/-- Let `A` be an integral domain. If a fractional ideal `I` of `A` in `FractionRing A` equals
`spanSingleton (algebraMap A (FractionRing A) a)⁻¹ * J` for a nonzero `a : A` and an ideal `J`
of `A` that is a unit as a fractional ideal, then `I` is a unit. -/
private lemma isUnit_of_eq_spanSingleton_mul {I : FractionalIdeal A⁰ (FractionRing A)} {a : A}
    {J : Ideal A} (ha : a ≠ 0)
    (hI : I = FractionalIdeal.spanSingleton A⁰ (algebraMap A (FractionRing A) a)⁻¹ * ↑J)
    (hJ : IsUnit (J : FractionalIdeal A⁰ (FractionRing A))) : IsUnit I := by
  have ha_inv_ne : (algebraMap A (FractionRing A) a)⁻¹ ≠ 0 := by
    simp [ha]
  have hspan_unit : IsUnit (FractionalIdeal.spanSingleton A⁰
      (algebraMap A (FractionRing A) a)⁻¹) :=
    (FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing A)).mp
      (FractionalIdeal.spanSingleton_mul_inv (FractionRing A) ha_inv_ne)
  rw [hI]
  exact IsUnit.mul hspan_unit hJ

/-- **Dedekind domains as the Noetherian domains where to contain is to divide.** An integral
domain $A$ is a Dedekind domain if and only if $A$ is Noetherian and, for all ideals $I$ and
$J$ of $A$, $I$ divides $J$ if and only if $J \subseteq I$.

Source: ATLAS NumberTheoryI Theorem 3.23, conditions (1) and (5). -/
theorem isDedekindDomain_iff_contain_isDivide :
    IsDedekindDomain A ↔
      IsNoetherianRing A ∧ ∀ I J : Ideal A, I ∣ J ↔ J ≤ I := by
  constructor
  · intro _
    exact ⟨inferInstance, fun I J => Ideal.dvd_iff_le⟩
  · -- The Noetherian hypothesis is not needed here: invertibility
    -- of fractional ideals already forces it in Mathlib's proof.
    rintro ⟨-, hdvd⟩
    apply (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)).mpr
    intro I hI
    rw [FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing A)]
    obtain ⟨a, J, ha, hI_eq⟩ :=
      FractionalIdeal.exists_eq_spanSingleton_mul I
    have hJ_ne : J ≠ ⊥ := by
      intro heq
      apply hI
      rw [hI_eq, heq]
      simp
    obtain ⟨x, hxJ, hx0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot hJ_ne
    have hle : Ideal.span {x} ≤ J :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxJ)
    obtain ⟨K, hK⟩ := (hdvd J (Ideal.span {x})).mpr hle
    exact isUnit_of_eq_spanSingleton_mul ha hI_eq
      (isUnit_coeIdeal_of_mul_eq_span_singleton hx0 hK.symm)

/-- **Dedekind domains via principal products.** An integral domain $A$ is a Dedekind domain if
and only if for every nonzero ideal $I$ of $A$ there is an ideal $J$ of $A$ such that $IJ$ is a
nonzero principal ideal.

Source: ATLAS NumberTheoryI Theorem 3.23(6), corrected: the recorded condition omits both
nonzero qualifiers, which makes it vacuous (take $J = 0$). -/
theorem isDedekindDomain_iff_principalProduct :
    IsDedekindDomain A ↔
      ∀ I : Ideal A, I ≠ ⊥ →
        ∃ J : Ideal A, (I * J).IsPrincipal ∧ I * J ≠ ⊥ := by
  constructor
  · intro _ I hI
    obtain ⟨a, haI, ha0⟩ :=
      Submodule.exists_mem_ne_zero_of_ne_bot hI
    have ha_le : Ideal.span {a} ≤ I :=
      Ideal.span_le.mpr (Set.singleton_subset_iff.mpr haI)
    obtain ⟨J, hJ⟩ := Ideal.dvd_iff_le.mpr ha_le
    refine ⟨J, ?_, ?_⟩
    · rw [← hJ]
      exact ⟨⟨a, rfl⟩⟩
    · rw [← hJ]
      rwa [Ne, Ideal.span_singleton_eq_bot]
  · intro h6
    apply (isDedekindDomain_iff_mul_inv_cancel (K := FractionRing A)).mpr
    intro I hI
    rw [FractionalIdeal.mul_inv_cancel_iff_isUnit (FractionRing A)]
    have hI0 : I ≠ 0 := by
      rwa [FractionalIdeal.bot_eq_zero] at hI
    obtain ⟨a, aI, ha, hI_eq⟩ :=
      FractionalIdeal.exists_eq_spanSingleton_mul I
    have haI_ne : aI ≠ ⊥ := by
      have hne := FractionalIdeal.ideal_factor_ne_zero hI0 hI_eq
      rwa [ne_eq, Ideal.zero_eq_bot] at hne
    obtain ⟨J, hIJ_princ, hIJ_ne⟩ := h6 aI haI_ne
    obtain ⟨⟨c, hc⟩⟩ := hIJ_princ
    have hc0 : c ≠ 0 := by
      intro h
      apply hIJ_ne
      rw [hc, h]
      simp
    exact isUnit_of_eq_spanSingleton_mul ha hI_eq
      (isUnit_coeIdeal_of_mul_eq_span_singleton hc0 hc)

/-- **Equivalent characterizations of Dedekind domains.** For an integral domain $A$, the
following are equivalent: (1) $A$ is a Dedekind domain; (2) $A$ is Noetherian and, for all
ideals $I$ and $J$ of $A$, $I$ divides $J$ if and only if $J \subseteq I$; (3) for every
nonzero ideal $I$ of $A$ there is an ideal $J$ of $A$ such that $IJ$ is a nonzero principal
ideal.

Source: ATLAS NumberTheoryI Theorem 3.23, conditions (1), (5) and (6), with (6) corrected by
the two nonzero qualifiers. -/
theorem isDedekindDomain_tfae_contain_isDivide_principalProduct :
    List.TFAE
      [IsDedekindDomain A,
       IsNoetherianRing A ∧ ∀ I J : Ideal A, I ∣ J ↔ J ≤ I,
       ∀ I : Ideal A, I ≠ ⊥ →
         ∃ J : Ideal A, (I * J).IsPrincipal ∧ I * J ≠ ⊥] := by
  tfae_have 1 ↔ 2 := isDedekindDomain_iff_contain_isDivide
  tfae_have 1 ↔ 3 := isDedekindDomain_iff_principalProduct
  tfae_finish
