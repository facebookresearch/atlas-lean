/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType.lean`
and
`P2M/Sol/S_Algebra_ringKrullDim_eq_toENat_trdeg_of_finiteType.lean`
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

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.SetTheory.Cardinal.ENat
public import MathlibExt.RingTheory.Ideal.IntegralKrullDim

import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.NoetherNormalization

@[expose] public section

universe u v

namespace Algebra

/-- The Krull dimension of a finite-type domain over a field equals its
transcendence degree over that field. -/
public theorem ringKrullDim_eq_toENat_trdeg_of_finiteType
    (k : Type u) (A : Type v) [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] :
    ringKrullDim A = (Cardinal.toENat (Algebra.trdeg k A) : WithBot ℕ∞) := by
  obtain ⟨s, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg k A
  let : Algebra (MvPolynomial (Fin s) k) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin s) k) A := ⟨fun a => hint a⟩
  have hdim : ringKrullDim A = s := by
    have h := ringKrullDim_eq_of_integral_of_injective
      (A := MvPolynomial (Fin s) k) (B := A) hinj
    simp [h, ringKrullDim_eq_zero_of_field]
  have htr : Algebra.trdeg k A = s := by
    have : FaithfulSMul (MvPolynomial (Fin s) k) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
    have : IsScalarTower k (MvPolynomial (Fin s) k) A :=
      IsScalarTower.of_algebraMap_eq fun r => (g.commutes r).symm
    have hB := (IsTranscendenceBasis.mvPolynomial (Fin s) k).algebraMap_comp (A := A)
    have h1 := hB.lift_cardinalMk_eq_trdeg
    rw [Cardinal.mk_fin, Cardinal.lift_natCast] at h1
    have h2 : Cardinal.lift.{0} (Algebra.trdeg k A) =
        Cardinal.lift.{0} (s : Cardinal.{v}) := by
      rw [Cardinal.lift_natCast]
      exact h1.symm
    exact Cardinal.lift_injective h2
  rw [hdim, htr, Cardinal.toENat_nat]
  rfl

end Algebra
