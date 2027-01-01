/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.GaussLemma
public import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid

/-!
# Polynomial content over a fraction field

We keep the scalar representative rather than choosing a normalization. The representatives
of a given content differ by units of the base ring, not arbitrary units of the field.
-/

namespace Polynomial

/-- Let $A$ be a unique factorization domain with fraction field $F$. A scalar $c \in F$
represents the content of $f \in F[X]$ if $f = cg$ for a primitive $g \in A[X]$, mapping
coefficients into $F$. Representatives are taken modulo multiplication by units of $A$.
The domain, factorization and fraction field assumptions specify the setting for this
unit ambiguity; the factorization equation itself needs only the algebra structure.

Source: [J. S. Milne, *A Primer of Commutative Algebra* (version 4.03, §4, p. 16,
between Propositions 4.5 and 4.6)][milne2020primer] (not read; unverified). -/
@[expose] public def IsFractionFieldContent (A : Type*) [ringA : CommRing A]
    [_domainA : IsDomain A] [_ufdA : UniqueFactorizationMonoid A] {F : Type*}
    [fieldF : Field F] [alg : Algebra A F] [_frac : IsFractionRing A F] (f : F[X]) (c : F) : Prop :=
  ∃ g : A[X], g.IsPrimitive ∧ f = C c * g.map (algebraMap A F)

/-- Given one content $c$ of a polynomial over the fraction field of a unique factorization
domain $A$, the contents are exactly the multiples of $c$ by units of $A$, including when
$c = 0$. This characterization is derived here. -/
public theorem IsFractionFieldContent.iff_exists_unit_mul {A F : Type*} [ringA : CommRing A]
    [domainA : IsDomain A] [ufdA : UniqueFactorizationMonoid A] [fieldF : Field F]
    [alg : Algebra A F] [frac : IsFractionRing A F] {f : F[X]} {c d : F}
    (hc : IsFractionFieldContent A f c) :
    IsFractionFieldContent A f d ↔ ∃ u : Aˣ, d = algebraMap A F u * c := by
  obtain ⟨p, hp, rfl⟩ := hc
  constructor
  · rintro ⟨q, hq, he⟩
    have hinj := IsFractionRing.injective A F
    by_cases h : c = 0
    · have hq' : q.map (algebraMap A F) ≠ 0 := (Polynomial.map_eq_zero_iff hinj).not.mpr hq.ne_zero
      have hd : d = 0 := by simpa [h, hq'] using he.symm
      exact ⟨1, by simp [h, hd]⟩
    -- Primitivity of q forces the ratio to lie in A, then primitivity of p makes it a unit.
    have heq : C (d / c) * q.map (algebraMap A F) = p.map (algebraMap A F) := by
      apply mul_left_cancel₀ (C_ne_zero.mpr h)
      rw [← mul_assoc, ← _root_.map_mul, mul_div_cancel₀ _ h, he]
    have hl : C (d / c) ∈ lifts (algebraMap A F) :=
      hq.mul_map_mem_lifts_iff.mp ⟨p, heq.symm⟩
    have hr := (lifts_iff_coeff_lifts _).mp hl 0
    rw [coeff_C_zero] at hr
    obtain ⟨a, ha⟩ := hr
    have hu : IsUnit a := by
      apply hp a
      refine ⟨q, Polynomial.map_injective _ hinj ?_⟩
      rw [Polynomial.map_mul, map_C, ha, heq]
    exact ⟨hu.unit, by rw [IsUnit.unit_spec, ha, div_mul_cancel₀ _ h]⟩
  · rintro ⟨u, rfl⟩
    have hm : C (u : A) * (C (↑u⁻¹ : A) * p) = p := by
      rw [← mul_assoc, ← _root_.map_mul, Units.mul_inv, C_1, one_mul]
    refine ⟨_, isPrimitive_of_dvd hp (dvd_of_mul_left_eq _ hm), ?_⟩
    rw [mul_comm _ c, _root_.map_mul, mul_assoc, ← map_C, ← Polynomial.map_mul, hm]

end Polynomial
