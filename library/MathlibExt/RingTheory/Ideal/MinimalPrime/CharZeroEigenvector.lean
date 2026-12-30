/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_DeligneSerre_exists_charZero_eigenvector_of_residual_character.lean`
and
`P2M/Sol/S_DeligneSerre_exists_charZero_eigenvector_of_residual_character.lean`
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

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Noetherian.Basic

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization

@[expose] public section

private theorem exists_minimalPrime_le {T : Type*} [CommRing T] [Module.Finite ℤ T]
    [Module.IsTorsionFree ℤ T] (𝔪 : Ideal T) (h𝔪 : 𝔪.IsPrime) :
    ∃ 𝔭 ∈ minimalPrimes T, 𝔭 ≤ 𝔪 ∧ ∀ (n : ℤ), (algebraMap ℤ T) n ∈ 𝔭 → n = 0 := by
  haveI := h𝔪
  haveI : 𝔪.LiesOver (𝔪.under ℤ) := ⟨rfl⟩
  haveI : (𝔪.under ℤ).IsPrime := Ideal.IsPrime.under ℤ 𝔪
  obtain ⟨P, hP𝔪, hPprime, hPover⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (p := (⊥ : Ideal ℤ)) (q := 𝔪.under ℤ) 𝔪 bot_le
  haveI := hPprime
  obtain ⟨𝔭, h𝔭min, h𝔭P⟩ := Ideal.exists_minimalPrimes_le (I := (⊥ : Ideal T)) (J := P) bot_le
  refine ⟨𝔭, h𝔭min, h𝔭P.trans hP𝔪, fun n hn => ?_⟩
  have hnP : algebraMap ℤ T n ∈ P := h𝔭P hn
  have hthis : n ∈ P.under ℤ := hnP
  rw [← hPover.over] at hthis
  simpa using hthis

private theorem charZero_quotient {T : Type*} [CommRing T] (𝔭 : Ideal T)
    (h𝔭 : ∀ (n : ℤ), (algebraMap ℤ T) n ∈ 𝔭 → n = 0) : CharZero (T ⧸ 𝔭) := by
  refine ⟨fun m n hmn => ?_⟩
  have h : algebraMap ℤ T ((m : ℤ) - (n : ℤ)) ∈ 𝔭 := by
    rw [map_sub]
    have hcast : ∀ k : ℕ, (Ideal.Quotient.mk 𝔭) (algebraMap ℤ T (k : ℤ)) = (k : T ⧸ 𝔭) := by
      intro k; push_cast; simp
    have hm : (Ideal.Quotient.mk 𝔭) (algebraMap ℤ T (m : ℤ)) =
        (Ideal.Quotient.mk 𝔭) (algebraMap ℤ T (n : ℤ)) := by
      rw [hcast m, hcast n, hmn]
    rwa [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem] at hm
  have hzero := h𝔭 _ h
  omega

/-- **Lifting a residual character through a characteristic-zero minimal prime.** Let `T` be a
commutative ring that is finitely generated and torsion-free as a `ℤ`-module, let `M` be a finitely
generated faithful `T`-module, and let `χ : T → k` be a ring homomorphism to a field. Then there is
a minimal prime `𝔭` of `T` contained in `ker χ` such that no nonzero integer lies in `𝔭`, the
quotient `T ⧸ 𝔭` has characteristic zero, and `χ` factors through `T ⧸ 𝔭`. Moreover there is a
nonzero `x ∈ M` whose annihilator in `T` is exactly `𝔭`, so that `T` acts on `x` through `T ⧸ 𝔭` (a
Deligne–Serre lifting). -/
public theorem DeligneSerre.exists_charZero_eigenvector_of_residual_character
    {T : Type*} [CommRing T] [Module.Finite ℤ T] [Module.IsTorsionFree ℤ T]
    {M : Type*} [AddCommGroup M] [Module T M] [Module.Finite T M] [FaithfulSMul T M]
    {k : Type*} [Field k] (χ : T →+* k) :
    ∃ 𝔭 ∈ minimalPrimes T,
      𝔭 ≤ RingHom.ker χ ∧
        (∀ (n : ℤ), (algebraMap ℤ T) n ∈ 𝔭 → n = 0) ∧
          CharZero (T ⧸ 𝔭) ∧
            (∃ red : T ⧸ 𝔭 →+* k, red.comp (Ideal.Quotient.mk 𝔭) = χ) ∧
              ∃ x : M,
                x ≠ 0 ∧
                  (∀ p ∈ 𝔭, p • x = 0) ∧
                    (∀ (r : T), r • x = 0 → r ∈ 𝔭) ∧
                      ∀ (h h' : T), (Ideal.Quotient.mk 𝔭) h =
                        (Ideal.Quotient.mk 𝔭) h' → h • x = h' • x := by
  obtain ⟨𝔭, h𝔭min, h𝔭le, h𝔭char⟩ :=
    exists_minimalPrime_le (RingHom.ker χ) (RingHom.ker_isPrime χ)
  haveI h𝔭prime : 𝔭.IsPrime := h𝔭min.1.1
  have hred : ∃ red : T ⧸ 𝔭 →+* k, red.comp (Ideal.Quotient.mk 𝔭) = χ :=
    ⟨Ideal.Quotient.lift 𝔭 χ fun a ha => by
      have hker : a ∈ RingHom.ker χ := h𝔭le ha
      rwa [RingHom.mem_ker] at hker, rfl⟩
  haveI : IsNoetherianRing T := IsNoetherianRing.of_finite ℤ T
  have hmin : 𝔭 ∈ (Module.annihilator T M).minimalPrimes := by
    rw [Module.annihilator_eq_bot.mpr inferInstance]
    exact h𝔭min
  obtain ⟨_, x, hx⟩ := isAssociatedPrime_iff.mp
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes T M hmin)
  simp only [SetLike.ext_iff, Submodule.mem_colon_singleton, Submodule.mem_bot] at hx
  have hx0 : x ≠ 0 := by
    intro h
    apply h𝔭prime.ne_top
    rwa [Ideal.eq_top_iff_one, hx, one_smul]
  refine ⟨𝔭, h𝔭min, h𝔭le, h𝔭char, charZero_quotient 𝔭 h𝔭char, hred, x, hx0,
    fun r => (hx r).mp, fun r => (hx r).mpr, fun h h' hhh => ?_⟩
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hhh
  have hz := (hx _).mp hhh
  rwa [sub_smul, sub_eq_zero] at hz
