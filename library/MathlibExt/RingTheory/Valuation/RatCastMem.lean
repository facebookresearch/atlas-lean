/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

https://github.com/anthropics/fermats-last-theorem
at commit 6e837e75355538c7f80bab5b956861e86c4eacc2:
`Theorems/Thm_ValuationSubring_ratCast_mem_iff_padicValRat_nonneg.lean` and
`P2M/Sol/S_ValuationSubring_ratCast_mem_iff_padicValRat_nonneg.lean`,
together with the integer and natural-number valuation lemmas they build on.
Copyright 2026 Anthropic, PBC
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The source is machine-generated proof code built around a proof-extraction
framework; the statement and proof are reused here with that machinery
removed and the name restated in Mathlib style.

The upstream NOTICE also credits Mathlib (https://github.com/leanprover-community/mathlib4):
Copyright (c) the respective Mathlib authors, as recorded in the headers of
the Mathlib source files.
Released under the Apache License, Version 2.0.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

import MathlibExt.RingTheory.Valuation.ResidueChar

/-!
# Rational membership in a valuation subring

A nonzero rational number lies in a valuation subring of a characteristic-zero
field exactly when its `q`-adic valuation is nonnegative, provided the
valuation of `q` itself is less than one.
-/

@[expose] public section

namespace ValuationSubring

private theorem valuation_intCast_eq_pow_padicValInt {K : Type*} [Field K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {z : ℤ} (hz : z ≠ 0) : A.valuation (z : K) = A.valuation (q : K) ^ padicValInt q z := by
  haveI : Fact q.Prime := ⟨hq⟩
  set v : ℕ := multiplicity q z.natAbs with hv
  have hn0 : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz
  have hdvd : q ^ v ∣ z.natAbs := pow_multiplicity_dvd q z.natAbs
  obtain ⟨c, hc⟩ := hdvd
  have hqc : ¬q ∣ c := by
    rintro ⟨d, rfl⟩
    have : q ^ (v + 1) ∣ z.natAbs := ⟨d, by rw [hc]; ring⟩
    exact pow_succ_multiplicity_not_dvd hn0 this
  have hcval : A.valuation (c : K) = 1 := by
    have := A.charP_residueField_of_liesOverPrime q hA
    have hu : IsUnit (c : A) := by
      rwa [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast, ne_eq,
        CharP.cast_eq_zero_iff _ q]
    simpa using (A.valuation_eq_one_iff _).mp hu
  have habs : A.valuation (z : K) = A.valuation ((z.natAbs : ℤ) : K) := by
    rcases Int.natAbs_eq z with h | h
    · rw [← h]
    · conv_lhs => rw [h]
      rw [Int.cast_neg, Valuation.map_neg]
  have hpv : padicValInt q z = v := rfl
  rw [habs, hpv, Int.cast_natCast, hc, Nat.cast_mul, Nat.cast_pow, map_mul, map_pow, hcval,
    mul_one]

private theorem valuation_ratCast_eq_zpow_padicValRat {K : Type*} [Field K] [CharZero K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {r : ℚ} (hr : r ≠ 0) :
    A.valuation (r : K) = A.valuation (q : K) ^ padicValRat q r := by
  have hnum : r.num ≠ 0 := Rat.num_ne_zero.mpr hr
  have hden : (r.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr r.den_nz
  have hq0 : A.valuation (q : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hq.ne_zero)
  have hcast : (r : K) = (r.num : K) / ((r.den : ℤ) : K) := by
    rw [Rat.cast_def]; push_cast; rfl
  rw [hcast, map_div₀, A.valuation_intCast_eq_pow_padicValInt hq hA hnum,
    A.valuation_intCast_eq_pow_padicValInt hq hA hden, padicValRat_def,
    padicValInt.of_nat, zpow_sub₀ hq0, zpow_natCast, zpow_natCast]

/-- A nonzero rational lies in a valuation subring of a characteristic-zero
field exactly when its `q`-adic valuation is nonnegative, provided the
valuation of the prime `q` is less than one. -/
public theorem ratCast_mem_iff_padicValRat_nonneg {K : Type*} [Field K] [CharZero K]
    (A : ValuationSubring K) {q : ℕ} (hq : q.Prime) (hA : A.valuation (q : K) < 1)
    {r : ℚ} (hr : r ≠ 0) : (r : K) ∈ A ↔ 0 ≤ padicValRat q r := by
  have hq0 : A.valuation (q : K) ≠ 0 :=
    (Valuation.ne_zero_iff _).mpr (by exact_mod_cast hq.ne_zero)
  rw [← A.valuation_le_one_iff, A.valuation_ratCast_eq_zpow_padicValRat hq hA hr]
  exact zpow_le_one_iff_right_of_lt_one₀ (zero_lt_iff.mpr hq0) hA

end ValuationSubring
