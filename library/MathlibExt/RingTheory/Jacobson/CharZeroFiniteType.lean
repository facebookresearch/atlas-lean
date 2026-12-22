/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_Algebra_FiniteType_exists_isMaximal_natCast_mem_of_ne_of_charZero.lean`
and
`P2M/Sol/S_Algebra_FiniteType_exists_isMaximal_natCast_mem_of_ne_of_charZero.lean`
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

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Int.Basic
public import Mathlib.RingTheory.Ideal.Int
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Integral
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.RingTheory.Ideal.NatInt
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Tactic.Linarith

@[expose] public section

/-- **The integers form a Jacobson ring.** Every prime ideal of `ℤ` is the intersection of the
maximal ideals containing it: a nonzero prime ideal is maximal because `ℤ` has finite quotients,
and the zero ideal is the Jacobson radical of `ℤ`, since `x * x + 1` is a unit only for
`x = 0`. -/
instance Int.isJacobsonRing : IsJacobsonRing ℤ := by
  apply isJacobsonRing_iff_prime_eq.mpr
  intro P hP
  by_cases h : P = ⊥
  · subst P
    apply le_antisymm _ Ideal.le_jacobson
    intro x hx
    have hu := Ring.mem_jacobson_iff.mp (by simpa only [Ideal.jacobson_bot] using hx) x
    rcases Int.isUnit_iff.mp hu with h | h
    · simp only [Ideal.mem_bot]
      nlinarith [sq_nonneg x]
    · nlinarith [sq_nonneg x]
  · let := hP
    let : P.IsMaximal := Ring.HasFiniteQuotients.maximalOfPrime h
    exact Ideal.jacobson_eq_self_of_isMaximal

private theorem exists_prime_natCast_eq_zero
    {K : Type*} [Field K] [Algebra ℤ K] [Algebra.FiniteType ℤ K] :
    ∃ p : ℕ, p.Prime ∧ (p : K) = 0 := by
  haveI := finite_of_finite_type_of_isJacobsonRing ℤ K
  haveI : Algebra.IsIntegral ℤ K := Algebra.IsIntegral.of_finite ℤ K
  obtain ⟨p, hp⟩ := CharP.exists K
  haveI : CharP K p := hp
  have hp0 : p ≠ 0 := by
    rintro rfl
    haveI : CharZero K := CharP.charP_to_charZero K
    have hinj : Function.Injective (algebraMap ℤ K) := RingHom.injective_int (algebraMap ℤ K)
    exact Int.not_isField
      ((Algebra.IsIntegral.isField_iff_isField hinj).2 (Field.toIsField K))
  have hpp : p.Prime := (CharP.char_is_prime_or_zero K p).resolve_right hp0
  exact ⟨p, hpp, CharP.cast_eq_zero K p⟩

private theorem exists_prime_natCast_mem
    {B : Type*} [CommRing B] [Algebra ℤ B] [Algebra.FiniteType ℤ B]
    (𝔪 : Ideal B) (h𝔪 : 𝔪.IsMaximal) :
    ∃ p : ℕ, p.Prime ∧ (p : B) ∈ 𝔪 := by
  letI : Field (B ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  obtain ⟨p, hpp, hp⟩ := exists_prime_natCast_eq_zero (K := B ⧸ 𝔪)
  refine ⟨p, hpp, ?_⟩
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
  exact hp

/-- A characteristic-zero domain of finite type over `ℤ` has maximal ideals
containing two distinct prime natural numbers. -/
public theorem Algebra.FiniteType.exists_isMaximal_natCast_mem_of_ne_of_charZero
    {A : Type*} [CommRing A] [IsDomain A] [CharZero A] [Algebra ℤ A]
    [Algebra.FiniteType ℤ A] :
    ∃ (p₁ p₂ : ℕ) (𝔪₁ 𝔪₂ : Ideal A), p₁.Prime ∧ p₂.Prime ∧ p₁ ≠ p₂ ∧
      𝔪₁.IsMaximal ∧ 𝔪₂.IsMaximal ∧ (p₁ : A) ∈ 𝔪₁ ∧ (p₂ : A) ∈ 𝔪₂ := by
  classical
  haveI : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := ℤ) (B := A)
  obtain ⟨𝔪₁, h𝔪₁⟩ := Ideal.exists_maximal A
  obtain ⟨p₁, hp₁, hp₁m⟩ := exists_prime_natCast_mem 𝔪₁ h𝔪₁
  have hp₁0 : (p₁ : A) ≠ 0 := by exact_mod_cast hp₁.ne_zero
  let B := Localization.Away (p₁ : A)
  haveI : IsDomain B :=
    IsLocalization.isDomain_localization
      (powers_le_nonZeroDivisors_of_noZeroDivisors hp₁0)
  obtain ⟨𝔫, h𝔫⟩ := Ideal.exists_maximal B
  obtain ⟨h𝔪₂, hp₁not⟩ :=
    (IsLocalization.isMaximal_iff_isMaximal_disjoint B (p₁ : A) 𝔫).1 h𝔫
  obtain ⟨p₂, hp₂, hp₂m⟩ := exists_prime_natCast_mem (𝔫.under A) h𝔪₂
  have hne : p₁ ≠ p₂ := by
    rintro rfl
    exact hp₁not hp₂m
  exact ⟨p₁, p₂, 𝔪₁, 𝔫.under A, hp₁, hp₂, hne, h𝔪₁, h𝔪₂, hp₁m, hp₂m⟩
