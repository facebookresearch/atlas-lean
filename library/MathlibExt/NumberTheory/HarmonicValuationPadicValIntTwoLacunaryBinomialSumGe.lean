/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import MathlibExt.NumberTheory.HarmonicValuation

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Valuation of lacunary binomial differences

This module proves `MetaMathlibExt.padicValInt_two_lacunary_binomial_sum_ge`.
-/

namespace MetaMathlibExt

@[expose] public section

section Helpers

private lemma pow_two_dvd_choose {n N j : ℕ} (hN : 0 < N) (hj : 0 < j)
    (hjn : j ≤ n) : 2 ^ (padicValNat 2 N - Nat.log 2 n) ∣ N.choose j := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hjN : j ≤ N
  · have hc : N.choose j ≠ 0 := (Nat.choose_pos hjN).ne'
    have hc' : (N - 1).choose (j - 1) ≠ 0 :=
      (Nat.choose_pos (Nat.sub_le_sub_right hjN 1)).ne'
    have hid : N * (N - 1).choose (j - 1) = N.choose j * j := by
      obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
      simpa using Nat.add_one_mul_choose_eq s t
    have hv := congrArg (multiplicity 2) hid
    rw [Nat.multiplicity_mul hN.ne' hc', Nat.multiplicity_mul hc hj.ne'] at hv
    have hlog : multiplicity 2 j ≤ Nat.log 2 n :=
      (multiplicity_le_nat_log j).trans (Nat.log_mono_right hjn)
    rw [Nat.padicValNat_def]
    exact (Nat.pow_dvd_iff_le_multiplicity (by decide) hc).2 (by omega)
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact dvd_zero _

private lemma pow_two_dvd_choose_sub {n N k : ℕ} (hN : 0 < N) (hkn : k ≤ n) :
    (2 : ℤ) ^ (padicValNat 2 N - Nat.log 2 n) ∣
      ((n + N).choose k : ℤ) - (n.choose k : ℤ) := by
  have hsum : ((n + N).choose k : ℤ) =
      ∑ j ∈ Finset.range (k + 1), (N.choose j : ℤ) * (n.choose (k - j) : ℤ) := by
    rw [Nat.add_comm n N, Nat.add_choose_eq]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    push_cast
    rfl
  have heq : ((n + N).choose k : ℤ) - (n.choose k : ℤ) =
      ∑ j ∈ Finset.range k, (N.choose (j + 1) : ℤ) * (n.choose (k - (j + 1)) : ℤ) := by
    rw [Finset.sum_range_succ'] at hsum
    simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.cast_one, one_mul] at hsum
    omega
  rw [heq]
  refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left ?_ _
  have hd := pow_two_dvd_choose hN (Nat.zero_lt_succ j)
    ((Nat.succ_le_of_lt (Finset.mem_range.mp hj)).trans hkn)
  exact_mod_cast hd

private lemma choose_sub_pos {n N k : ℕ} (hN : 0 < N) (hk : 0 < k) (hkn : k ≤ n) :
    0 < ((n + N).choose k : ℤ) - (n.choose k : ℤ) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hp := Nat.choose_pos (show j ≤ n by omega)
  have hid := Nat.choose_succ_succ n j
  simp only [Nat.succ_eq_add_one] at hid
  have hmono : (n + 1).choose (j + 1) ≤ (n + N).choose (j + 1) :=
    Nat.choose_mono (j + 1) (show n + 1 ≤ n + N by omega)
  have hlt : n.choose (j + 1) < (n + N).choose (j + 1) := by omega
  exact sub_pos.mpr (by exact_mod_cast hlt)

end Helpers

/-- **Theorem 7**: for positive integers `a ≤ n`, `b`, and `N` with
`ν₂(N) ≥ ⌊log₂ n⌋`,
`ν₂(∑_{m=1}^{⌊n/a⌋} (C(n + N, am) - C(n, am)) 2^{bm}) ≥ ν₂(N) - ⌊log₂ n⌋ + b`.

Source: Lengyel, *On the 2-Adic Valuation of Differences of Harmonic
Numbers*, INTEGERS 24 (2024), Article A27, Theorem 7, equation (5.1). -/
public theorem padicValInt_two_lacunary_binomial_sum_ge (a b n N : ℕ) (ha : 0 < a)
    (hb : 0 < b) (han : a ≤ n) (hN : 0 < N) (hv : Nat.log 2 n ≤ padicValNat 2 N) :
    (padicValNat 2 N : ℤ) - Nat.log 2 n + b ≤
      padicValInt 2 (∑ m ∈ Finset.Icc 1 (n / a),
        (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m))
    := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hindex {m : ℕ} (hm : m ∈ Finset.Icc 1 (n / a)) : 0 < a * m ∧ a * m ≤ n := by
    obtain ⟨hm0, hm⟩ := Finset.mem_Icc.mp hm
    exact ⟨Nat.mul_pos ha (by omega), by
      have h := (Nat.le_div_iff_mul_le ha).mp hm
      simpa only [Nat.mul_comm] using h⟩
  have hd : (2 : ℤ) ^ (padicValNat 2 N - Nat.log 2 n + b) ∣
      ∑ m ∈ Finset.Icc 1 (n / a),
        (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m) := by
    refine Finset.dvd_sum fun m hm => ?_
    rw [pow_add]
    apply mul_dvd_mul (pow_two_dvd_choose_sub hN (hindex hm).2)
    apply pow_dvd_pow
    have hm0 := (Finset.mem_Icc.mp hm).1
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hm0 hb.le
  have hp : 0 < ∑ m ∈ Finset.Icc 1 (n / a),
      (((n + N).choose (a * m) : ℤ) - (n.choose (a * m) : ℤ)) * 2 ^ (b * m) := by
    apply Finset.sum_pos
    · intro m hm
      exact mul_pos (choose_sub_pos hN (hindex hm).1 (hindex hm).2)
        (pow_pos (by decide) _)
    · exact ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, (Nat.le_div_iff_mul_le ha).mpr (by simpa)⟩⟩
  have hv' := (padicValInt_dvd_iff _ _).mp hd
  have hbound := hv'.resolve_left hp.ne'
  have hcast : ((padicValNat 2 N - Nat.log 2 n + b : ℕ) : ℤ) =
      (padicValNat 2 N : ℤ) - Nat.log 2 n + b := by
    rw [Nat.cast_add, Nat.cast_sub hv]
  rw [← hcast]
  exact_mod_cast hbound

end

end MetaMathlibExt
