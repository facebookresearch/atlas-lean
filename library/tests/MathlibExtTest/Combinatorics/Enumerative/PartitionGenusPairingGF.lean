/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.PartitionGenusPairingGF
import Mathlib.Tactic.NormNum

/-! # Leading pairing counts in positive genus -/

open MetaMathlibExt

-- The first possible nonzero coefficients in genera one and two count labeled pairings.
example : partitionGenusCount 4 (Multiset.replicate 2 2) 1 = 1 ∧
    partitionGenusCount 8 (Multiset.replicate 4 2) 2 = 21 := by
  have leadingPairingCoeff (d : ℕ) (Q : Polynomial ℚ) (r : ℚ) :
      PowerSeries.coeff d (PowerSeries.X ^ d * (Q : PowerSeries ℚ) *
        PowerSeries.rescale (-4 : ℚ) (PowerSeries.binomialSeries ℚ r)) = Q.eval 0 := by
    rw [mul_assoc, PowerSeries.coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul]
    have hQ : PowerSeries.constantCoeff (Q : PowerSeries ℚ) = Q.eval 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe,
        Polynomial.coeff_zero_eq_eval_zero]
    have hB : PowerSeries.constantCoeff
        (PowerSeries.rescale (-4 : ℚ) (PowerSeries.binomialSeries ℚ r)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.binomialSeries_coeff]
      simp
    rw [hQ, hB, mul_one]
  constructor
  · obtain ⟨Q, _, h0, h⟩ := pairing_genus_generatingFunction (g := 1) (hg := by decide)
    have hc := congrArg (PowerSeries.coeff (2 * 1)) h
    rw [PowerSeries.coeff_mk, leadingPairingCoeff] at hc
    norm_num [Nat.factorial] at h0
    exact_mod_cast hc.trans h0
  · obtain ⟨Q, _, h0, h⟩ := pairing_genus_generatingFunction (g := 2) (hg := by decide)
    have hc := congrArg (PowerSeries.coeff (2 * 2)) h
    rw [PowerSeries.coeff_mk, leadingPairingCoeff] at hc
    norm_num [Nat.factorial] at h0
    exact_mod_cast hc.trans h0
