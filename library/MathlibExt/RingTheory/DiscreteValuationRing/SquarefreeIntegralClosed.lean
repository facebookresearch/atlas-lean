/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_IsDiscreteValuationRing_isIntegrallyClosedIn_adjoin_singleton_of_squarefree.lean`
and
`P2M/Sol/S_IsDiscreteValuationRing_isIntegrallyClosedIn_adjoin_singleton_of_squarefree.lean`
(https://github.com/anthropics/fermats-last-theorem):
Compared with the source files at commit
`6e837e75355538c7f80bab5b956861e86c4eacc2`.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The upstream NOTICE also credits:
Mathlib — https://github.com/leanprover-community/mathlib4
Copyright (c) the respective Mathlib authors, as recorded in the headers of the
Mathlib source files.
Released under the Apache License, Version 2.0.
The source is machine-generated proof code built around a proof-extraction
framework; the statements and proofs are reused here with that machinery
removed and the names restated in Mathlib style.
-/

module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.RingTheory.Nilpotent.Lemmas
import MathlibExt.RingTheory.IntegralClosure.IsIntegrallyClosedInAway

@[expose] public section

open Polynomial IsLocalRing

private theorem isReduced_quotient_span_singleton_of_squarefree {R : Type*}
    [CommRing R] [DecompositionMonoid R] {f : R} (hf : Squarefree f) :
    IsReduced (R ⧸ Ideal.span {f}) := by
  rw [← Ideal.isRadical_iff_quotient_reduced, ← isRadical_iff_span_singleton]
  exact hf.isRadical

/-- Dedekind's squarefree-reduction criterion: if `ϖ` is an irreducible
element of a discrete valuation ring `O`, `F` is a field with an injective
`O`-algebra structure map, `α ∈ F` is integral over `O`, the reduction of the
minimal polynomial of `α` modulo `ϖ` is squarefree, and for every `x ∈ F`,
some `n ∈ ℕ` satisfies `ϖ ^ n x ∈ O[α]`, then `O[α]` is integrally closed in
`F`. -/
public theorem IsDiscreteValuationRing.isIntegrallyClosedIn_adjoin_singleton_of_squarefree
    {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    {ϖ : O} (hϖ : Irreducible ϖ)
    {F : Type*} [Field F] [Algebra O F] [FaithfulSMul O F]
    {α : F} (hα : IsIntegral O α)
    (hsq : Squarefree ((minpoly O α).map
      (Ideal.Quotient.mk (Ideal.span {ϖ}))))
    (hgen : ∀ x : F, ∃ n : ℕ, algebraMap O F ϖ ^ n * x ∈
      Algebra.adjoin O {α}) :
    IsIntegrallyClosedIn (Algebra.adjoin O {α}) F := by
  set B : Subalgebra O F := Algebra.adjoin O {α} with hB
  have hinjOF : Function.Injective (algebraMap O F) :=
    FaithfulSMul.algebraMap_injective O F
  have hϖF : algebraMap O F ϖ ≠ 0 := (map_ne_zero_iff _ hinjOF).mpr hϖ.ne_zero
  set ϖB : B := algebraMap O B ϖ with hϖB_def
  have hϖBval : (ϖB : F) = algebraMap O F ϖ := rfl
  have hϖB0 : ϖB ≠ 0 := fun h => hϖF (by rw [← hϖBval, h]; rfl)
  have hϖB : ϖB ∈ nonZeroDivisors B := mem_nonZeroDivisors_iff_ne_zero.mpr hϖB0
  haveI : IsReduced (B ⧸ Ideal.span {ϖB}) := by
    have hmax : (Ideal.span {ϖ}).IsMaximal := by
      rw [← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
      exact IsLocalRing.maximalIdeal.isMaximal (R := O)
    letI : Field (O ⧸ Ideal.span {ϖ}) := Ideal.Quotient.field (Ideal.span {ϖ})
    have e : AdjoinRoot (minpoly O α) ≃ₐ[O] B := minpoly.equivAdjoin hα
    have hJ : Ideal.span {ϖB} =
        Ideal.map (e : AdjoinRoot (minpoly O α) →+* B)
          (Ideal.map (AdjoinRoot.of (minpoly O α)) (Ideal.span {ϖ})) := by
      rw [Ideal.map_map, Ideal.map_span, Set.image_singleton]
      congr 2
      change algebraMap O B ϖ = e (algebraMap O (AdjoinRoot (minpoly O α)) ϖ)
      rw [AlgEquiv.commutes]
    let e1 := Ideal.quotientEquivAlg
      (Ideal.map (AdjoinRoot.of (minpoly O α)) (Ideal.span {ϖ}))
      (Ideal.span {ϖB}) e hJ
    let e2 := AdjoinRoot.quotEquivQuotMap (minpoly O α) (Ideal.span {ϖ})
    haveI : IsReduced (Polynomial (O ⧸ Ideal.span {ϖ}) ⧸
        Ideal.span (Set.singleton ((minpoly O α).map
          (Ideal.Quotient.mk (Ideal.span {ϖ}))))) :=
      isReduced_quotient_span_singleton_of_squarefree hsq
    exact isReduced_of_injective (e1.symm.trans e2).toRingEquiv
      (e1.symm.trans e2).toRingEquiv.injective
  haveI : IsLocalization.Away ϖB F := by
    rw [IsLocalization.Away, isLocalization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff y ϖB).mp hy
      rw [map_pow]
      exact IsUnit.pow n (isUnit_iff_ne_zero.mpr (by
        rw [show algebraMap B F ϖB = algebraMap O F ϖ from rfl]; exact hϖF))
    · intro s
      obtain ⟨n, hn⟩ := hgen s
      refine ⟨⟨⟨algebraMap O F ϖ ^ n * s, hn⟩,
        ⟨ϖB ^ n, n, rfl⟩⟩, ?_⟩
      change s * (algebraMap O F ϖ) ^ n = algebraMap O F ϖ ^ n * s
      ring
    · intro a b h
      refine ⟨1, ?_⟩
      have hab : a = b := Subtype.val_injective h
      rw [hab]
  exact isIntegrallyClosedIn_of_isReduced_quotient_span_singleton ϖB hϖB F
