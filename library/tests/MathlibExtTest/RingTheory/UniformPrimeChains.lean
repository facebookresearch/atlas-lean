/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.UniformPrimeChains
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.PID

/-! # Tests for the dimension formulas of rings with a common length of maximal prime chains -/

namespace MathlibExtTest.RingTheory.UniformPrimeChains

open WantedExt.RingTheory.UniformPrimeChainsWanted

private theorem ringKrullDim_int : ringKrullDim ℤ = 1 :=
  IsPrincipalIdealRing.ringKrullDim_eq_one ℤ Int.not_isField

private instance : FiniteRingKrullDim ℤ :=
  finiteRingKrullDim_iff_ne_bot_and_top.mpr (by rw [ringKrullDim_int]; exact ⟨by decide, by decide⟩)

-- The zero ideal and `(2)` as points of `Spec ℤ`.
private def zero : PrimeSpectrum ℤ := ⟨⊥, Ideal.isPrime_bot⟩
private def two : PrimeSpectrum ℤ := ⟨Ideal.span {((2 : ℕ) : ℤ)}, inferInstance⟩

private theorem zero_le (Q : PrimeSpectrum ℤ) : zero ≤ Q := bot_le (a := Q.asIdeal)

private theorem zero_ne_two : zero ≠ two := fun h ↦ by
  have h' : (⊥ : Ideal ℤ) = Ideal.span {((2 : ℕ) : ℤ)} := congrArg PrimeSpectrum.asIdeal h
  have : ((2 : ℕ) : ℤ) ∈ (⊥ : Ideal ℤ) := h' ▸ Ideal.subset_span (Set.mem_singleton _)
  simp at this

-- Every maximal chain of primes of `ℤ` has length `1`.
private theorem chains_int : ∀ c : LTSeries (PrimeSpectrum ℤ),
    IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = 1 := by
  intro c hc
  have hle : (c.length : WithBot ℕ∞) ≤ 1 := by
    rw [← ringKrullDim_int]
    exact Order.LTSeries.length_le_krullDim c
  have hle : c.length ≤ 1 := by exact_mod_cast hle
  refine le_antisymm hle (Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_)
  -- A one-term chain is not maximal: the zero ideal or `(2)` can be added to it.
  have mem (y : PrimeSpectrum ℤ) (hy : y ≤ c 0 ∨ c 0 ≤ y) : y = c 0 := by
    have hy' : ∀ i, y ≤ c i ∨ c i ≤ y := fun i ↦ by
      obtain rfl : i = 0 := Fin.ext (by omega)
      exact hy
    have : y ∈ Set.range c := by
      rw [hc.2 (hc.1.insert fun z ⟨i, hi⟩ _ ↦ hi ▸ hy' i) (Set.subset_insert _ _)]
      exact Set.mem_insert _ _
    obtain ⟨i, rfl⟩ := this
    exact congrArg c (Fin.ext (by omega))
  have h0 := mem zero (Or.inl (zero_le _))
  exact zero_ne_two (h0.trans (mem two (Or.inr (h0 ▸ zero_le two))).symm)

-- For `P = (2)` in `ℤ`: the localization at `(2)` has dimension `1`, `(2)` has height `1`,
-- and the maximal chains of `Spec (ℤ ⧸ (2))` have a common length.
example : ringKrullDim (Localization.AtPrime (Ideal.span {((2 : ℕ) : ℤ)})) = 1 :=
  ((quotientAndLocalDimensions ℤ ⟨1, chains_int⟩ _).2.2 inferInstance).trans ringKrullDim_int

example : ((Ideal.span {((2 : ℕ) : ℤ)}).height : WithBot ℕ∞) = 1 := by
  have h := (quotientAndLocalDimensions ℤ ⟨1, chains_int⟩ (Ideal.span {((2 : ℕ) : ℤ)})).2.1
  rwa [ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
    inferInstance), add_zero, ringKrullDim_int] at h

example : ∃ n : ℕ, ∀ c : LTSeries (PrimeSpectrum (ℤ ⧸ Ideal.span {((2 : ℕ) : ℤ)})),
    IsMaxChain (· ≤ ·) (Set.range c.toFun) → c.length = n :=
  (quotientAndLocalDimensions ℤ ⟨1, chains_int⟩ _).1.2

end MathlibExtTest.RingTheory.UniformPrimeChains
