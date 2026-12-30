/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`Theorems/Thm_PowerSeries_mem_span_of_coeff_mul_X_sub_C_pow_sub_X_pow_mem_span.lean`
and
`P2M/Sol/S_PowerSeries_mem_span_of_coeff_mul_X_sub_C_pow_sub_X_pow_mem_span.lean`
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

public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.Polynomial.Identities

@[expose] public section

namespace PowerSeries

variable {A : Type*} [CommRing A]

private theorem coeff_shift_of_lt (u : PowerSeries A) (a : A) {k n : ℕ} (hk : k < n) :
    ∃ c : A, coeff k (u * (X - C a) ^ n - X ^ n) =
      a * (-(n : A) * coeff k (u * X ^ (n - 1)) + a * c) := by
  obtain ⟨G, hG⟩ := Polynomial.powAddExpansion X (-C a) n
  refine ⟨coeff k (u * G), ?_⟩
  have he : u * (X - C a) ^ n - X ^ n =
      (u - 1) * X ^ n - C ((n : A) * a) * (u * X ^ (n - 1)) + C (a ^ 2) * (u * G) := by
    rw [sub_eq_add_neg X (C a), hG, map_mul, map_natCast, map_pow]
    ring
  rw [he, map_add, map_sub, coeff_mul_X_pow', ite_eq_right hk.not_ge, coeff_C_mul, coeff_C_mul]
  ring

/-- Recover a shift parameter from one next-to-leading coefficient in an
arbitrary ideal of a local ring.

If `a` lies in the maximal ideal, `n ≥ 1` is invertible in `A`, the constant
coefficient of `u` is a unit, and
`coeff (n - 1) (u * (X - C a) ^ n - X ^ n) ∈ I` for an ideal `I`, then
`a ∈ I`. No domain, principal-ideal, or all-lower-coefficients hypothesis
is needed. -/
public theorem mem_of_coeff_pred_mem [IsLocalRing A] (u : PowerSeries A)
    (hu : IsUnit (constantCoeff u))
    {a : A} (ha : a ∈ IsLocalRing.maximalIdeal A) {n : ℕ} (hn : 1 ≤ n) (hnu : IsUnit (n : A))
    (I : Ideal A) (h : coeff (n - 1) (u * ((X : PowerSeries A) - C a) ^ n - X ^ n) ∈ I) :
    a ∈ I := by
  obtain ⟨c, hc⟩ := coeff_shift_of_lt u a (Nat.sub_lt hn Nat.one_pos)
  rw [hc, coeff_mul_X_pow', ite_eq_left le_rfl, Nat.sub_self, coeff_zero_eq_constantCoeff] at h
  have hunit : IsUnit (-(n : A) * constantCoeff u + a * c) := by
    have h1 : IsUnit (-(n : A) * constantCoeff u) := (hnu.neg).mul hu
    have h2 : a * c ∈ IsLocalRing.maximalIdeal A := Ideal.mul_mem_right _ _ ha
    by_contra hnot
    have h3 : -(n : A) * constantCoeff u + a * c ∈ IsLocalRing.maximalIdeal A :=
      (IsLocalRing.mem_maximalIdeal _).mpr hnot
    have h4 : -(n : A) * constantCoeff u ∈ IsLocalRing.maximalIdeal A := by
      have hsub := Ideal.sub_mem _ h3 h2
      rwa [add_sub_cancel_right] at hsub
    exact (IsLocalRing.mem_maximalIdeal _).mp h4 h1
  obtain ⟨w, hw⟩ := hunit
  have hfactor : a = a * (-(n : A) * constantCoeff u + a * c) * ↑w⁻¹ := by
    rw [← hw, mul_assoc, Units.mul_inv, mul_one]
  rw [hfactor]
  exact I.mul_mem_right _ h

/-- Recover a shift parameter, and divisibility of the remaining low
coefficients, from the coefficients of `u * (X - C a) ^ n - X ^ n` lying in
the principal ideal spanned by `π`.

If every coefficient below degree `n` lies in `Ideal.span {π}`, then
`a ∈ Ideal.span {π}`, and every coefficient in degree `k` with
`k + 2 ≤ n` lies in the smaller ideal `Ideal.span {π * a}`. -/
public theorem mem_span_of_coeff_mul_X_sub_C_pow_sub_X_pow_mem_span
    [IsLocalRing A] (n : ℕ) (hn : IsUnit (n : A))
    (u : PowerSeries A) (hu : IsUnit (constantCoeff u))
    (a : A) (ha : a ∈ IsLocalRing.maximalIdeal A) (π : A)
    (h : ∀ k < n, coeff k (u * (X - C a) ^ n - X ^ n) ∈ Ideal.span {π}) :
    a ∈ Ideal.span {π} ∧
      ∀ k, k + 2 ≤ n → coeff k (u * (X - C a) ^ n - X ^ n) ∈ Ideal.span {π * a} := by
  have hn1 : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · exfalso; rw [h0, Nat.cast_zero] at hn; exact not_isUnit_zero hn
    · exact hpos
  have ha_mem : a ∈ Ideal.span {π} :=
    mem_of_coeff_pred_mem u hu ha hn1 hn (Ideal.span {π}) (h (n - 1) (by omega))
  refine ⟨ha_mem, fun k hk => ?_⟩
  obtain ⟨d, hd⟩ := coeff_shift_of_lt u a (show k < n by omega)
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp ha_mem
  rw [hd, coeff_mul_X_pow', ite_eq_right (by omega), Ideal.mem_span_singleton']
  exact ⟨b * d, by rw [← hb]; ring⟩

end PowerSeries
