/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.Enumerative.Partition.FrobeniusPartitions
public import MathlibExt.Combinatorics.Enumerative.Partition.QEulerProduct
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.ZMod
import all MathlibExt.Analysis.SpecialFunctions.JacobiTripleProduct
import all MathlibExt.Combinatorics.Enumerative.Partition.LevelFiveEulerDissection
import all MathlibExt.Combinatorics.Enumerative.Partition.MercaSignedTriangularSum
import all MathlibExt.Combinatorics.Enumerative.Partition.MercaTwiceSquareSum
import MathlibExt.Combinatorics.Enumerative.Partition.QSeriesTransfer
import all MathlibExt.Combinatorics.Enumerative.Partition.RamanujanPartitionCongruence
import all MathlibExt.Combinatorics.Enumerative.Partition.ReciprocalEulerDissection

/-!
# Congruences and 2-dissection for Frobenius partitions with 4 repetitions

We prove the 2-dissection of the generating function of `φ₄(n)` and the modulo-5 congruences
for `φ₄(10n + 6)` and `φ₄(10n + 1)` from Sarmah and Gayan (2025).

## References

* Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4 Repetitions*,
  INTEGERS 25 (2025), Article A17, pp. 1–17, Theorems 1, 5, and 6.
-/

open PowerSeries

namespace MetaMathlibExt

namespace FrobeniusPartitionsFourRepetitionsComplete

open Analysis.SpecialFunctions.JacobiTripleProduct
open ReciprocalEulerDissection QSeriesTransfer
open one_div_f1_cube_f5_two_dissection

/-! ### Laurent series constant-term extraction on the unit circle -/

private lemma sum_root_of_unity_zpow (K : ℕ) (hK : 0 < K) (m : ℤ) :
    (∑ j ∈ Finset.range K,
        (Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))) ^ (m * (j : ℤ))) =
      if (K : ℤ) ∣ m then (K : ℂ) else 0 := by
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))
  have hωK : ω ^ K = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    rw [mul_div_cancel₀ _ hK']
    exact Complex.exp_two_pi_mul_I
  have hterm : ∀ j : ℕ, ω ^ (m * (j : ℤ)) = (ω ^ m) ^ j := fun j => by
    rw [zpow_mul, zpow_natCast]
  simp_rw [hterm]
  split_ifs with hd
  · obtain ⟨t, rfl⟩ := hd
    have h1 : ω ^ ((K : ℤ) * t) = 1 := by
      rw [zpow_mul, zpow_natCast, hωK, one_zpow]
    simp [h1]
  · have hne : ω ^ m ≠ 1 := by
      intro h1
      dsimp [ω] at h1
      rw [← Complex.exp_int_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨t, ht⟩ := h1
      have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
      have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hEq : (m : ℂ) = (t : ℂ) * (K : ℂ) := by
        have hmul := congrArg (· * (K : ℂ)) ht
        have h' : (m : ℂ) * (2 * Real.pi * Complex.I) =
            (t : ℂ) * (K : ℂ) * (2 * Real.pi * Complex.I) := by
          have hdiv : (m : ℂ) * (2 * Real.pi * Complex.I / (K : ℂ)) * (K : ℂ) =
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
            field_simp [hK']
          linear_combination hmul - hdiv
        exact mul_right_cancel₀ hpi h'
      have hInt : m = t * (K : ℤ) := by exact_mod_cast hEq
      exact hd ⟨t, by linarith⟩
    rw [geom_sum_eq hne]
    have hpow : (ω ^ m) ^ K = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hωK, one_zpow]
    simp [hpow]

private lemma laurent_coeff_zero_eq {a b : ℤ → ℂ}
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖))
    (heq : ∀ z : ℂ, ‖z‖ = 1 → (∑' m : ℤ, a m * z ^ m) = ∑' m : ℤ, b m * z ^ m) :
    a 0 = b 0 := by
  let c : ℤ → ℂ := fun m => a m - b m
  have hc : Summable (fun m => ‖c m‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun m => norm_sub_le (a m) (b m)) (ha.add hb)
  have hcz : ∀ z : ℂ, ‖z‖ = 1 → (∑' m : ℤ, c m * z ^ m) = 0 := by
    intro z hz
    have hza : Summable (fun m => a m * z ^ m) := by
      apply Summable.of_norm
      simpa [norm_mul, norm_zpow, hz] using ha
    have hzb : Summable (fun m => b m * z ^ m) := by
      apply Summable.of_norm
      simpa [norm_mul, norm_zpow, hz] using hb
    have hsub : (fun m => c m * z ^ m) = fun m => a m * z ^ m - b m * z ^ m := by
      ext m; dsimp [c]; ring
    rw [hsub, hza.tsum_sub hzb, heq z hz, sub_self]
  suffices h0 : c 0 = 0 from sub_eq_zero.mp h0
  by_contra hne
  have hpos : 0 < ‖c 0‖ := norm_pos_iff.mpr hne
  have hS : ∃ S : Finset ℤ, (∑' m : {m : ℤ // m ∈ (S : Set ℤ)ᶜ}, ‖c m‖) < ‖c 0‖ := by
    have ht := hc.hasSum
    rw [HasSum, SummationFilter.unconditional_filter, Metric.tendsto_atTop] at ht
    obtain ⟨S, hS⟩ := ht ‖c 0‖ hpos
    refine ⟨S, ?_⟩
    have hsplit := hc.sum_add_tsum_compl (s := S)
    have hdist := hS S le_rfl
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  obtain ⟨S, hS⟩ := hS
  let K : ℕ := (S.sup (fun m => m.natAbs)) + 1
  have hK : 0 < K := Nat.succ_pos _
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / (K : ℂ))
  have hωnorm : ∀ j : ℕ, ‖ω ^ (j : ℤ)‖ = 1 := by
    intro j
    rw [norm_zpow]
    have h1 : ‖ω‖ = 1 := by
      dsimp [ω]
      rw [show 2 * Real.pi * Complex.I / (K : ℂ) = ((2 * Real.pi / (K : ℝ) : ℝ) : ℂ) * Complex.I
        by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [h1]
  have hsum0 : (∑ j ∈ Finset.range K, ∑' m : ℤ, c m * (ω ^ (j : ℤ)) ^ m) = 0 := by
    apply Finset.sum_eq_zero
    intro j _
    exact hcz (ω ^ (j : ℤ)) (hωnorm j)
  have hswap : (∑ j ∈ Finset.range K, ∑' m : ℤ, c m * (ω ^ (j : ℤ)) ^ m) =
      ∑' m : ℤ, c m * (if (K : ℤ) ∣ m then (K : ℂ) else 0) := by
    rw [← Summable.tsum_finsetSum]
    · apply tsum_congr
      intro m
      rw [← Finset.mul_sum]
      congr 1
      have hpow : ∀ j : ℕ, (ω ^ (j : ℤ)) ^ m = ω ^ (m * (j : ℤ)) := fun j => by
        rw [← zpow_mul, mul_comm]
      simp_rw [hpow]
      exact sum_root_of_unity_zpow K hK m
    · intro j _
      apply Summable.of_norm
      have h1 : ∀ m : ℤ, ‖c m * (ω ^ (j : ℤ)) ^ m‖ = ‖c m‖ := fun m => by
        rw [norm_mul, norm_zpow, hωnorm j, one_zpow, mul_one]
      simpa only [h1] using hc
  rw [hswap] at hsum0
  have hdiv : (∑' m : ℤ, if (K : ℤ) ∣ m then c m else 0) = 0 := by
    have hK' : (K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hK)
    have hmul : (∑' m : ℤ, c m * (if (K : ℤ) ∣ m then (K : ℂ) else 0)) =
        (K : ℂ) * ∑' m : ℤ, if (K : ℤ) ∣ m then c m else 0 := by
      rw [← tsum_mul_left]
      apply tsum_congr
      intro m
      split_ifs <;> ring
    rw [hmul] at hsum0
    exact (mul_eq_zero.mp hsum0).resolve_left hK'
  have hsm : Summable (fun m : ℤ => if (K : ℤ) ∣ m then c m else 0) := by
    apply Summable.of_norm
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hc
    intro m; split_ifs <;> simp [norm_nonneg]
  have hsplit := hsm.sum_add_tsum_compl (s := ({0} : Finset ℤ))
  rw [Finset.sum_singleton, ite_eq_left (dvd_zero _), hdiv] at hsplit
  have hneg : c 0 = -(∑' m : {m : ℤ // m ∈ (({0} : Finset ℤ) : Set ℤ)ᶜ},
      if (K : ℤ) ∣ (m : ℤ) then c m else 0) := by
    linear_combination hsplit
  have hnorm_le : ‖c 0‖ ≤ ∑' m : {m : ℤ // m ∈ (S : Set ℤ)ᶜ}, ‖c m‖ := by
    rw [hneg, norm_neg]
    have h1 := norm_tsum_le_tsum_norm (hsm.subtype (fun m => m ∈ (({0} : Finset ℤ) : Set ℤ)ᶜ)).norm
    refine h1.trans ?_
    have hout : ∀ m : ℤ, m ≠ 0 → (K : ℤ) ∣ m → m ∉ S := by
      intro m hm hd hmem
      have hle : m.natAbs ≤ S.sup (fun x => x.natAbs) := Finset.le_sup (f := Int.natAbs) hmem
      have hd' : K ∣ m.natAbs := Int.natCast_dvd.mp hd
      have hge : K ≤ m.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hm) hd'
      omega
    have hA : (∑' m : {m : ℤ // m ∈ (({0} : Finset ℤ) : Set ℤ)ᶜ},
        ‖if (K : ℤ) ∣ (m : ℤ) then c m else 0‖) =
        ∑' m : ℤ, if m ≠ 0 ∧ (K : ℤ) ∣ m then ‖c m‖ else 0 := by
      rw [← tsum_subtype_eq_of_support_subset (s := (({0} : Finset ℤ) : Set ℤ)ᶜ)]
      · apply tsum_congr
        rintro ⟨m, hm⟩
        have hm0 : m ≠ 0 := by simpa using hm
        by_cases hd : (K : ℤ) ∣ m <;> simp [hm0, hd]
      · intro m hm
        simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
        exact by simpa using hm.1.1
    have hB : (∑' m : {m : ℤ // m ∈ (S : Set ℤ)ᶜ}, ‖c m‖) =
        ∑' m : ℤ, if m ∉ S then ‖c m‖ else 0 := by
      have h1 : (∑' m : {m : ℤ // m ∈ (S : Set ℤ)ᶜ}, if (m : ℤ) ∉ S then ‖c m‖ else 0) =
          ∑' m : ℤ, if m ∉ S then ‖c m‖ else 0 :=
        tsum_subtype_eq_of_support_subset (s := (S : Set ℤ)ᶜ)
          (f := fun m : ℤ => if m ∉ S then ‖c m‖ else 0) (fun m hm => by
            simp only [Function.mem_support, ne_eq, ite_eq_right_iff, not_forall] at hm
            simpa using hm.1)
      refine (tsum_congr fun m => ?_).trans h1
      have hm' : (m : ℤ) ∉ S := m.2
      simp [hm']
    dsimp only [Function.comp_apply]
    rw [hA, hB]
    apply Summable.tsum_le_tsum _ _ _
    · intro m
      by_cases h1 : m ≠ 0 ∧ (K : ℤ) ∣ m
      · rw [ite_eq_left h1, ite_eq_left (hout m h1.1 h1.2)]
      · rw [ite_eq_right h1]
        split_ifs <;> positivity
    · exact Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by split_ifs <;> simp [norm_nonneg]) hc
    · exact Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
        (fun m => by split_ifs <;> simp [norm_nonneg]) hc
  linarith

private lemma laurent_coeff_eq {a b : ℤ → ℂ} (k : ℤ)
    (ha : Summable (fun m => ‖a m‖)) (hb : Summable (fun m => ‖b m‖))
    (heq : ∀ z : ℂ, ‖z‖ = 1 → (∑' m : ℤ, a m * z ^ m) = ∑' m : ℤ, b m * z ^ m) :
    a k = b k := by
  have h := laurent_coeff_zero_eq (a := fun m => a (m + k)) (b := fun m => b (m + k))
    ((Equiv.addRight k).summable_iff.mpr ha)
    ((Equiv.addRight k).summable_iff.mpr hb)
    (fun z hz => by
      have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
      have h1 : (∑' m : ℤ, a (m + k) * z ^ m) = (∑' m : ℤ, a m * z ^ m) * z ^ (-k) := by
        rw [← tsum_mul_right, ← (Equiv.addRight k).tsum_eq (fun m => a m * z ^ m * z ^ (-k))]
        apply tsum_congr; intro m; dsimp
        rw [mul_assoc, ← zpow_add₀ hz0, add_neg_cancel_right]
      have h2 : (∑' m : ℤ, b (m + k) * z ^ m) = (∑' m : ℤ, b m * z ^ m) * z ^ (-k) := by
        rw [← tsum_mul_right, ← (Equiv.addRight k).tsum_eq (fun m => b m * z ^ m * z ^ (-k))]
        apply tsum_congr; intro m; dsimp
        rw [mul_assoc, ← zpow_add₀ hz0, add_neg_cancel_right]
      rw [h1, h2, heq z hz])
  simpa using h

/-! ### Fifth root of unity identities -/

private noncomputable def zeta5 : ℂ := Complex.exp (2 * Real.pi * Complex.I / 5)

private lemma zeta5_pow_five : zeta5 ^ 5 = 1 := by
  dsimp [zeta5]
  rw [← Complex.exp_nat_mul]
  have h5 : ((5 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 5) = 2 * Real.pi * Complex.I := by
    push_cast; ring
  rw [h5]
  exact Complex.exp_two_pi_mul_I

private lemma zeta5_ne_one : zeta5 ≠ 1 := by
  intro h
  dsimp [zeta5] at h
  rw [Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have h1 : (1 : ℂ) = 5 * (k : ℂ) := by
    have hmul := congrArg (· * 5) hk
    have h' : (1 : ℂ) * (2 * Real.pi * Complex.I) =
        (5 * (k : ℂ)) * (2 * Real.pi * Complex.I) := by
      have hdiv : (2 * Real.pi * Complex.I / 5 : ℂ) * 5 = 2 * Real.pi * Complex.I := by ring
      linear_combination hmul - hdiv
    exact mul_right_cancel₀ hpi h'
  have hInt : (1 : ℤ) = 5 * k := by exact_mod_cast h1
  omega

private lemma zeta5_ne_zero : zeta5 ≠ 0 := Complex.exp_ne_zero _

private lemma norm_zeta5 : ‖zeta5‖ = 1 := by
  dsimp [zeta5]
  rw [show 2 * Real.pi * Complex.I / 5 = ((2 * Real.pi / 5 : ℝ) : ℂ) * Complex.I by
    push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma zeta5_sum_eq_zero : 1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4 = 0 := by
  have h : (zeta5 - 1) * (1 + zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) = zeta5 ^ 5 - 1 := by ring
  rw [zeta5_pow_five, sub_self] at h
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr zeta5_ne_one)

private lemma prod_one_sub_zeta5_mul (x : ℂ) :
    (1 - zeta5 * x) * (1 - zeta5 ^ 2 * x) * (1 - zeta5 ^ 3 * x) * (1 - zeta5 ^ 4 * x) =
      1 + x + x ^ 2 + x ^ 3 + x ^ 4 := by
  have h5 : zeta5 ^ 5 = 1 := zeta5_pow_five
  have h6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, h5, one_mul]
  have h7 : zeta5 ^ 7 = zeta5 ^ 2 := by rw [pow_succ, h6, sq]
  have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by rw [pow_succ, h7]; ring
  have h9 : zeta5 ^ 9 = zeta5 ^ 4 := by rw [pow_succ, h8]; ring
  have h10 : zeta5 ^ 10 = 1 := by rw [show (10 : ℕ) = 5 * 2 by decide, pow_mul, h5, one_pow]
  have hs := zeta5_sum_eq_zero
  have hexp : (1 - zeta5 * x) * (1 - zeta5 ^ 2 * x) * (1 - zeta5 ^ 3 * x) * (1 - zeta5 ^ 4 * x) =
      1 - (zeta5 + zeta5 ^ 2 + zeta5 ^ 3 + zeta5 ^ 4) * x +
        (zeta5 ^ 3 + zeta5 ^ 4 + zeta5 ^ 5 + zeta5 ^ 5 + zeta5 ^ 6 + zeta5 ^ 7) * x ^ 2 -
        (zeta5 ^ 6 + zeta5 ^ 7 + zeta5 ^ 8 + zeta5 ^ 9) * x ^ 3 +
        zeta5 ^ 10 * x ^ 4 := by ring
  rw [hexp, h10, h9, h8, h7, h6, h5]
  linear_combination (-x + x ^ 2 - x ^ 3) * hs

private lemma prod_one_add_zeta5_mul (x : ℂ) :
    (1 + zeta5 * x) * (1 + zeta5 ^ 2 * x) * (1 + zeta5 ^ 3 * x) * (1 + zeta5 ^ 4 * x) =
      1 - x + x ^ 2 - x ^ 3 + x ^ 4 := by
  have h := prod_one_sub_zeta5_mul (-x)
  linear_combination h

private lemma one_add_pow_five_eq (x : ℂ) :
    (1 + x) * ((1 + zeta5 * x) * (1 + zeta5 ^ 2 * x) *
      (1 + zeta5 ^ 3 * x) * (1 + zeta5 ^ 4 * x)) = 1 + x ^ 5 := by
  rw [prod_one_add_zeta5_mul]
  ring

private lemma zeta5_zpow_mod_five (k : ℤ) : zeta5 ^ k = zeta5 ^ (k % 5) := by
  conv_lhs => rw [← Int.mul_ediv_add_emod k 5, zpow_add₀ zeta5_ne_zero, zpow_mul,
    show (zeta5 ^ (5 : ℤ)) = 1 from by exact_mod_cast zeta5_pow_five, one_zpow, one_mul]

/-! ### Generating function of `φ₄(n)` via Jacobi triple product -/

private def frobWeightCount (m : ℤ) (n : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin (n + 1) → Fin 5) × (Fin (n + 1) → Fin 5))).filter
    fun p => (∑ i : Fin (n + 1), (p.1 i : ℤ)) - (∑ i : Fin (n + 1), (p.2 i : ℤ)) = m ∧
      ∑ i : Fin (n + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (n + 1), (p.2 i : ℕ) * (i : ℕ) = n).card

private lemma frobWeightCount_zero (n : ℕ) :
    frobWeightCount 0 n = frobeniusPartitionRepCount 4 n := by
  unfold frobWeightCount frobeniusPartitionRepCount
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h1, h2⟩

private lemma frobWeightCount_eq_zero_of_gt {m : ℤ} {n : ℕ}
    (hm : 4 * (n + 1 : ℤ) < |m|) : frobWeightCount m n = 0 := by
  unfold frobWeightCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨h1, _⟩
  have hb1 : ∑ i : Fin (n + 1), (p.1 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
    calc ∑ i : Fin (n + 1), (p.1 i : ℤ)
        ≤ ∑ _i : Fin (n + 1), (4 : ℤ) := Finset.sum_le_sum fun i _ => by omega
      _ = 4 * (n + 1 : ℤ) := by simp [mul_comm]
  have hb2 : ∑ i : Fin (n + 1), (p.2 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
    calc ∑ i : Fin (n + 1), (p.2 i : ℤ)
        ≤ ∑ _i : Fin (n + 1), (4 : ℤ) := Finset.sum_le_sum fun i _ => by omega
      _ = 4 * (n + 1 : ℤ) := by simp [mul_comm]
  have hnn1 : 0 ≤ ∑ i : Fin (n + 1), (p.1 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
  have hnn2 : 0 ≤ ∑ i : Fin (n + 1), (p.2 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
  rw [← h1] at hm
  rcases le_or_gt 0 ((∑ i : Fin (n + 1), (p.1 i : ℤ)) - ∑ i : Fin (n + 1), (p.2 i : ℤ)) with h | h
  · rw [abs_of_nonneg h] at hm; omega
  · rw [abs_of_neg h] at hm; omega

private def frobTotalCount (n : ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin (n + 1) → Fin 5) × (Fin (n + 1) → Fin 5))).filter
    fun p => ∑ i : Fin (n + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (n + 1), (p.2 i : ℕ) * (i : ℕ) = n).card

private lemma sum_frobWeightCount (n : ℕ) :
    ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)), frobWeightCount m n =
      frobTotalCount n := by
  unfold frobWeightCount frobTotalCount
  rw [← Finset.card_biUnion]
  · congr 1
    ext p
    simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, _, h2⟩; exact h2
    · intro h2
      refine ⟨(∑ i : Fin (n + 1), (p.1 i : ℤ)) - (∑ i : Fin (n + 1), (p.2 i : ℤ)), ?_, rfl, h2⟩
      have hb1 : ∑ i : Fin (n + 1), (p.1 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
        calc ∑ i : Fin (n + 1), (p.1 i : ℤ)
            ≤ ∑ _i : Fin (n + 1), (4 : ℤ) := Finset.sum_le_sum fun i _ => by omega
          _ = 4 * (n + 1 : ℤ) := by simp [mul_comm]
      have hb2 : ∑ i : Fin (n + 1), (p.2 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
        calc ∑ i : Fin (n + 1), (p.2 i : ℤ)
            ≤ ∑ _i : Fin (n + 1), (4 : ℤ) := Finset.sum_le_sum fun i _ => by omega
          _ = 4 * (n + 1 : ℤ) := by simp [mul_comm]
      have hnn1 : 0 ≤ ∑ i : Fin (n + 1), (p.1 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
      have hnn2 : 0 ≤ ∑ i : Fin (n + 1), (p.2 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
      omega
  · intro m₁ _ m₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_filter] at hp₁ hp₂
    exact hne (hp₁.2.1.symm.trans hp₂.2.1)

private lemma real_euler_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    0 < ∏' k : ℕ, (1 - r ^ (k + 1)) := by
  have hm : Multipliable (fun k : ℕ => 1 - r ^ (k + 1)) := by
    simp_rw [sub_eq_add_neg]
    apply multipliable_one_add_of_summable
    simpa [pow_succ, norm_mul, norm_pow, abs_of_nonneg hr0] using
      (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hne : (∏' k : ℕ, (1 - r ^ (k + 1))) ≠ 0 := by
    simp_rw [sub_eq_add_neg]
    apply tprod_one_add_ne_zero_of_summable
    · intro k hk
      have h1 : r ^ (k + 1) = 1 := by linarith
      have hlt : r ^ (k + 1) < 1 := pow_lt_one₀ hr0 hr1 (Nat.succ_ne_zero k)
      linarith
    · simpa [pow_succ, norm_mul, norm_pow, abs_of_nonneg hr0] using
        (summable_geometric_of_lt_one hr0 hr1).mul_right r
  have hnn : 0 ≤ ∏' k : ℕ, (1 - r ^ (k + 1)) := by
    apply ge_of_tendsto hm.hasProd.tendsto_prod_nat
    filter_upwards with N
    apply Finset.prod_nonneg
    intro k _
    have : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
    linarith
  exact lt_of_le_of_ne hnn hne.symm

private lemma real_euler_le_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    (∏' k : ℕ, (1 - r ^ (k + 1))) ≤ ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) := by
  have hm : Multipliable (fun k : ℕ => 1 - r ^ (k + 1)) := by
    simp_rw [sub_eq_add_neg]
    apply multipliable_one_add_of_summable
    simpa [pow_succ, norm_mul, norm_pow, abs_of_nonneg hr0] using
      (summable_geometric_of_lt_one hr0 hr1).mul_right r
  apply le_of_tendsto hm.hasProd.tendsto_prod_nat
  filter_upwards [Filter.eventually_ge_atTop N] with M hM
  rw [← Finset.prod_sdiff (Finset.range_mono hM)]
  have hnn : 0 ≤ ∏ k ∈ Finset.range N, (1 - r ^ (k + 1)) :=
    Finset.prod_nonneg fun k _ => by have := pow_le_one₀ hr0 hr1.le (n := k + 1); linarith
  have hle1 : (∏ k ∈ Finset.range M \ Finset.range N, (1 - r ^ (k + 1))) ≤ 1 := by
    have h := Finset.prod_induction (p := fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
      (f := fun k : ℕ => 1 - r ^ (k + 1)) (s := Finset.range M \ Finset.range N)
      (fun a b ha hb => ⟨mul_nonneg ha.1 hb.1, by nlinarith⟩)
      ⟨zero_le_one, le_rfl⟩
      (fun k _ => ⟨by have := pow_le_one₀ hr0 hr1.le (n := k + 1); linarith,
                   by have : 0 ≤ r ^ (k + 1) := pow_nonneg hr0 _; linarith⟩)
    exact h.2
  nlinarith

private lemma fin_extend_sum {n N : ℕ} (hnN : n ≤ N) (f : Fin (n + 1) → Fin 5)
    (g : Fin 5 → ℕ → ℕ) (hg : ∀ k, g 0 k = 0) :
    (∑ i : Fin (N + 1), g (if h : (i : ℕ) < n + 1 then f ⟨i.1, h⟩ else 0) i.1) =
      ∑ i : Fin (n + 1), g (f i) i.1 := by
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (N + 1) => i.1 < n + 1))
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, by simp [Nat.lt_succ_iff.mp j.2], rfl⟩)
      (fun i hi => by simp [(Finset.mem_filter.mp hi).2])
  · intro i _ hi
    have hni : ¬ (i : ℕ) < n + 1 := by simpa using hi
    simp [hni, hg]

private lemma fin_restrict_sum {n N : ℕ} (hnN : n ≤ N) (f : Fin (N + 1) → Fin 5)
    (hf : ∀ i : Fin (N + 1), n + 1 ≤ (i : ℕ) → f i = 0)
    (g : Fin 5 → ℕ → ℕ) (hg : ∀ k, g 0 k = 0) :
    (∑ i : Fin (n + 1), g (f ⟨i.1, by omega⟩) i.1) = ∑ i : Fin (N + 1), g (f i) i.1 := by
  symm
  rw [← Finset.sum_subset (s₁ := Finset.univ.filter (fun i : Fin (N + 1) => i.1 < n + 1))
    (Finset.subset_univ _)]
  · refine Finset.sum_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun j _ => ⟨⟨j.1, by omega⟩, by simp [Nat.lt_succ_iff.mp j.2], rfl⟩)
      (fun _ _ => rfl)
  · intro i _ hi
    rw [hf i (by simpa using hi)]
    exact hg _

private lemma fin_zero_of_weight {n N : ℕ}
    (p : (Fin (N + 1) → Fin 5) × (Fin (N + 1) → Fin 5))
    (hwt : ∑ i : Fin (N + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
        ∑ i : Fin (N + 1), (p.2 i : ℕ) * (i : ℕ) = n) :
    ∀ i : Fin (N + 1), n + 1 ≤ (i : ℕ) → p.1 i = 0 ∧ p.2 i = 0 := by
  intro i hi
  constructor <;> by_contra hne
  · have hpos : 1 ≤ (p.1 i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hterm : (p.1 i : ℕ) * ((i : ℕ) + 1) ≤
        ∑ j : Fin (N + 1), (p.1 j : ℕ) * ((j : ℕ) + 1) :=
      Finset.single_le_sum (f := fun j : Fin (N + 1) => (p.1 j : ℕ) * ((j : ℕ) + 1))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmul : n + 1 ≤ (p.1 i : ℕ) * ((i : ℕ) + 1) := by nlinarith
    omega
  · have hpos : 1 ≤ (p.2 i : ℕ) := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne)
    have hterm : (p.2 i : ℕ) * (i : ℕ) ≤ ∑ j : Fin (N + 1), (p.2 j : ℕ) * (j : ℕ) :=
      Finset.single_le_sum (f := fun j : Fin (N + 1) => (p.2 j : ℕ) * (j : ℕ))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmul : n + 1 ≤ (p.2 i : ℕ) * (i : ℕ) := by nlinarith
    omega

private lemma summable_frobTotalCount {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (frobTotalCount n : ℝ) * r ^ n) := by
  set E : ℝ := ∏' k : ℕ, (1 - r ^ (k + 1))
  have hE : 0 < E := real_euler_pos hr0 hr1
  apply summable_of_sum_range_le (c := 5 / E ^ 2) (fun n => by positivity)
  intro N
  let P := (Fin (N + 1) → Fin 5) × (Fin (N + 1) → Fin 5)
  let wt : P → ℕ := fun p =>
    ∑ i : Fin (N + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
      ∑ i : Fin (N + 1), (p.2 i : ℕ) * (i : ℕ)
  have hle_all : (∑ n ∈ Finset.range N, (frobTotalCount n : ℝ) * r ^ n) ≤
      ∑ p : P, r ^ wt p := by
    have hcard : ∀ n ∈ Finset.range N,
        frobTotalCount n = ((Finset.univ : Finset P).filter (fun p => wt p = n)).card := by
      intro n hn
      have hnN : n ≤ N := le_of_lt (Finset.mem_range.mp hn)
      unfold frobTotalCount
      refine Finset.card_bij
        (fun p _ => (fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.1 ⟨i, h⟩ else 0,
                     fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.2 ⟨i, h⟩ else 0))
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        dsimp [wt]
        rw [fin_extend_sum hnN p.1 (fun x k => (x : ℕ) * (k + 1)) (fun _ => by simp),
            fin_extend_sum hnN p.2 (fun x k => (x : ℕ) * k) (fun _ => by simp)]
        exact hp
      · intro p₁ _ p₂ _ heq
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · have h := congrFun (congrArg Prod.fst heq) ⟨i.1, by omega⟩
          simpa [i.2] using h
        · have h := congrFun (congrArg Prod.snd heq) ⟨i.1, by omega⟩
          simpa [i.2] using h
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        have hq0 := fin_zero_of_weight q hq
        refine ⟨(fun i : Fin (n + 1) => q.1 ⟨i.1, by omega⟩,
                 fun i : Fin (n + 1) => q.2 ⟨i.1, by omega⟩), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [fin_restrict_sum hnN q.1 (fun i hi => (hq0 i hi).1)
                (fun x k => (x : ℕ) * (k + 1)) (fun _ => by simp),
              fin_restrict_sum hnN q.2 (fun i hi => (hq0 i hi).2)
                (fun x k => (x : ℕ) * k) (fun _ => by simp)]
          exact hq
        · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
          · dsimp; split_ifs with h
            · rfl
            · exact (hq0 i (by omega)).1.symm
          · dsimp; split_ifs with h
            · rfl
            · exact (hq0 i (by omega)).2.symm
    calc ∑ n ∈ Finset.range N, (frobTotalCount n : ℝ) * r ^ n
        = ∑ n ∈ Finset.range N,
            (((Finset.univ : Finset P).filter (fun p => wt p = n)).card : ℝ) * r ^ n := by
          apply Finset.sum_congr rfl
          intro n hn; rw [hcard n hn]
      _ = ∑ n ∈ Finset.range N, ∑ p ∈ (Finset.univ : Finset P).filter (fun p => wt p = n),
            r ^ wt p := by
          apply Finset.sum_congr rfl
          intro n _
          rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
            Finset.sum_const, nsmul_eq_mul]
      _ = ∑ p ∈ (Finset.univ : Finset P).filter (fun p => wt p ∈ Finset.range N), r ^ wt p := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (fun p hp => (Finset.mem_filter.mp hp).2)]
          apply Finset.sum_congr rfl
          intro n hn
          congr 1; ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ⟨h ▸ hn, h⟩, fun h => h.2⟩
      _ ≤ ∑ p : P, r ^ wt p :=
          Finset.sum_le_univ_sum_of_nonneg fun p => pow_nonneg hr0 _
  refine hle_all.trans ?_
  have hprod : (∑ p : P, r ^ wt p) =
      (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * ((i : ℕ) + 1))) *
      (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * (i : ℕ))) := by
    simp only [P, wt, pow_add]
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    congr 1
    · rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro f _; rw [Finset.prod_pow_eq_pow_sum]
    · rw [Fintype.prod_sum]
      apply Finset.sum_congr rfl; intro f _; rw [Finset.prod_pow_eq_pow_sum]
  rw [hprod]
  have hgeom : ∀ k : ℕ, 0 < k → (∑ j : Fin 5, r ^ ((j : ℕ) * k)) ≤ (1 - r ^ k)⁻¹ := by
    intro k hk
    have hpos : 0 < 1 - r ^ k := by
      have : r ^ k < 1 := pow_lt_one₀ hr0 hr1 (Nat.ne_of_gt hk)
      linarith
    have hmul : (1 - r ^ k) * (∑ j : Fin 5, r ^ ((j : ℕ) * k)) = 1 - r ^ (5 * k) := by
      rw [Fin.sum_univ_five]
      change (1 - r ^ k) * (r ^ (0 * k) + r ^ (1 * k) + r ^ (2 * k) + r ^ (3 * k) + r ^ (4 * k)) =
        1 - r ^ (5 * k)
      have h2 : r ^ (2 * k) = (r ^ k) ^ 2 := by rw [mul_comm, pow_mul]
      have h3 : r ^ (3 * k) = (r ^ k) ^ 3 := by rw [mul_comm, pow_mul]
      have h4 : r ^ (4 * k) = (r ^ k) ^ 4 := by rw [mul_comm, pow_mul]
      have h5 : r ^ (5 * k) = (r ^ k) ^ 5 := by rw [mul_comm, pow_mul]
      rw [zero_mul, pow_zero, one_mul, h2, h3, h4, h5]; ring
    have hnn5 : 0 ≤ r ^ (5 * k) := pow_nonneg hr0 _
    rw [inv_eq_one_div, le_div_iff₀ hpos, mul_comm]
    linarith
  have h1 : (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * ((i : ℕ) + 1))) ≤
      (∏ k ∈ Finset.range (N + 1), (1 - r ^ (k + 1)))⁻¹ := by
    rw [← Finset.prod_inv_distrib, ← Fin.prod_univ_eq_prod_range]
    gcongr with i _
    exact hgeom ((i : ℕ) + 1) (Nat.succ_pos _)
  have h2 : (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * (i : ℕ))) ≤
      5 * (∏ k ∈ Finset.range N, (1 - r ^ (k + 1)))⁻¹ := by
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, mul_zero, pow_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Fin.val_succ, Nat.cast_ofNat]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [← Finset.prod_inv_distrib, ← Fin.prod_univ_eq_prod_range]
    gcongr with i _
    exact hgeom ((i : ℕ) + 1) (Nat.succ_pos _)
  have hE1 : (∏ k ∈ Finset.range (N + 1), (1 - r ^ (k + 1)))⁻¹ ≤ E⁻¹ :=
    inv_anti₀ hE (real_euler_le_prod hr0 hr1 (N + 1))
  have hE2 : (∏ k ∈ Finset.range N, (1 - r ^ (k + 1)))⁻¹ ≤ E⁻¹ :=
    inv_anti₀ hE (real_euler_le_prod hr0 hr1 N)
  have hmul_le : (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * ((i : ℕ) + 1))) *
      (∏ i : Fin (N + 1), ∑ j : Fin 5, r ^ ((j : ℕ) * (i : ℕ))) ≤ E⁻¹ * (5 * E⁻¹) :=
    mul_le_mul (h1.trans hE1) (h2.trans (by gcongr))
      (Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun j _ => pow_nonneg hr0 _)
      (inv_nonneg.mpr hE.le)
  calc _ ≤ E⁻¹ * (5 * E⁻¹) := hmul_le
    _ = 5 / E ^ 2 := by ring

private lemma summable_frobWeightCount {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun p : ℤ × ℕ => (frobWeightCount p.1 p.2 : ℝ) * ‖q‖ ^ p.2) := by
  have htot := summable_frobTotalCount (norm_nonneg q) hq
  have hswap : Summable (fun p : ℕ × ℤ => (frobWeightCount p.2 p.1 : ℝ) * ‖q‖ ^ p.1) := by
    rw [summable_prod_of_nonneg (fun p => by positivity)]
    refine ⟨fun n => ?_, ?_⟩
    · apply summable_of_ne_finset_zero (s := Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)))
      intro m hm
      have hgt : 4 * (n + 1 : ℤ) < |m| := by
        rw [Finset.mem_Icc] at hm
        rcases le_or_gt 0 m with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      simp [frobWeightCount_eq_zero_of_gt hgt]
    · convert htot using 1
      ext n
      dsimp only
      rw [tsum_eq_sum (s := Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)))]
      · rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast sum_frobWeightCount n
      · intro m hm
        have hgt : 4 * (n + 1 : ℤ) < |m| := by
          rw [Finset.mem_Icc] at hm
          rcases le_or_gt 0 m with h | h
          · rw [abs_of_nonneg h]; omega
          · rw [abs_of_neg h]; omega
        simp [frobWeightCount_eq_zero_of_gt hgt]
  exact (Equiv.prodComm ℤ ℕ).summable_iff.mpr hswap

private noncomputable def frobFactor (z q : ℂ) (i : ℕ) : ℂ :=
  (∑ j : Fin 5, (z * q ^ (i + 1)) ^ (j : ℕ)) * (∑ j : Fin 5, (z⁻¹ * q ^ i) ^ (j : ℕ))

private lemma frobFactor_eq_prod_zeta5 (z q : ℂ) (i : ℕ) :
    frobFactor z q i =
      ((1 - zeta5 * z * q ^ (i + 1)) * (1 - zeta5 ^ 2 * z * q ^ (i + 1)) *
        (1 - zeta5 ^ 3 * z * q ^ (i + 1)) * (1 - zeta5 ^ 4 * z * q ^ (i + 1))) *
      ((1 - (zeta5 * z)⁻¹ * q ^ i) * (1 - (zeta5 ^ 2 * z)⁻¹ * q ^ i) *
        (1 - (zeta5 ^ 3 * z)⁻¹ * q ^ i) * (1 - (zeta5 ^ 4 * z)⁻¹ * q ^ i)) := by
  unfold frobFactor
  have hL : (∑ j : Fin 5, (z * q ^ (i + 1)) ^ (j : ℕ)) =
      (1 - zeta5 * z * q ^ (i + 1)) * (1 - zeta5 ^ 2 * z * q ^ (i + 1)) *
        (1 - zeta5 ^ 3 * z * q ^ (i + 1)) * (1 - zeta5 ^ 4 * z * q ^ (i + 1)) := by
    rw [Fin.sum_univ_five]
    have h := prod_one_sub_zeta5_mul (z * q ^ (i + 1))
    simpa [mul_assoc] using h.symm
  have hR : (∑ j : Fin 5, (z⁻¹ * q ^ i) ^ (j : ℕ)) =
      (1 - (zeta5 * z)⁻¹ * q ^ i) * (1 - (zeta5 ^ 2 * z)⁻¹ * q ^ i) *
        (1 - (zeta5 ^ 3 * z)⁻¹ * q ^ i) * (1 - (zeta5 ^ 4 * z)⁻¹ * q ^ i) := by
    rw [Fin.sum_univ_five]
    have h := prod_one_sub_zeta5_mul (z⁻¹ * q ^ i)
    have hinv1 : zeta5⁻¹ = zeta5 ^ 4 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ', zeta5_pow_five])
    have hinv2 : (zeta5 ^ 2)⁻¹ = zeta5 ^ 3 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_add, zeta5_pow_five])
    have hinv3 : (zeta5 ^ 3)⁻¹ = zeta5 ^ 2 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_add, zeta5_pow_five])
    have hinv4 : (zeta5 ^ 4)⁻¹ = zeta5 :=
      inv_eq_of_mul_eq_one_right (by rw [← pow_succ, zeta5_pow_five])
    simp only [mul_inv, hinv1, hinv2, hinv3, hinv4, Fin.isValue, Fin.val_zero, Fin.val_one,
      Fin.val_two, pow_zero, pow_one]
    have h3 : ((3 : Fin 5) : ℕ) = 3 := rfl
    have h4 : ((4 : Fin 5) : ℕ) = 4 := rfl
    rw [h3, h4]
    linear_combination -h
  rw [hL, hR]

private lemma multipliable_frobFactor {z q : ℂ} (hq : ‖q‖ < 1) :
    Multipliable (frobFactor z q) := by
  have hm : ∀ r : ℕ, Multipliable (fun i : ℕ =>
      (1 - zeta5 ^ r * z * q ^ (i + 1)) * (1 - (zeta5 ^ r * z)⁻¹ * q ^ i)) := by
    intro r
    have h1 := jtpHub_u2 q (zeta5 ^ r * z)⁻¹ hq
    have h2 := jtpHub_u1 q (zeta5 ^ r * z)⁻¹ hq
    simpa [inv_inv, mul_assoc] using h1.mul h2
  have hall := ((hm 1).mul (hm 2)).mul ((hm 3).mul (hm 4))
  refine ⟨_, hall.hasProd.congr_fun fun i => ?_⟩
  rw [frobFactor_eq_prod_zeta5]
  ring

private lemma hasSum_frobWeightCount_prod {z q : ℂ} (hz : ‖z‖ = 1) (hq : ‖q‖ < 1) :
    HasSum (fun p : ℤ × ℕ => (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2)
      (∏' i : ℕ, frobFactor z q i) := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hsum_abs :
      Summable (fun p : ℤ × ℕ => ‖(frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2‖) := by
    convert summable_frobWeightCount hq using 1
    ext ⟨m, n⟩
    simp [norm_zpow, norm_pow, hz]
  have hsum : Summable (fun p : ℤ × ℕ => (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) :=
    Summable.of_norm hsum_abs
  suffices hlim : Filter.Tendsto (fun N : ℕ => ∏ i ∈ Finset.range (N + 1), frobFactor z q i)
      Filter.atTop (nhds (∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2)) by
    have hprod_lim : Filter.Tendsto (fun N : ℕ => ∏ i ∈ Finset.range (N + 1), frobFactor z q i)
        Filter.atTop (nhds (∏' i : ℕ, frobFactor z q i)) :=
      ((multipliable_frobFactor hq).hasProd.tendsto_prod_nat).comp (Filter.tendsto_add_atTop_nat 1)
    rw [tendsto_nhds_unique hprod_lim hlim]
    exact hsum.hasSum
  have htot := summable_frobTotalCount (norm_nonneg q) hq
  have hmain_lim : Filter.Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
          (frobWeightCount m n : ℂ) * z ^ m * q ^ n)
      Filter.atTop (nhds (∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2)) := by
    have hswap : (∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) =
        ∑' n : ℕ, ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
          (frobWeightCount m n : ℂ) * z ^ m * q ^ n := by
      have hcomm : (∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) =
          ∑' p : ℕ × ℤ, (frobWeightCount p.2 p.1 : ℂ) * z ^ p.2 * q ^ p.1 :=
        ((Equiv.prodComm ℕ ℤ).tsum_eq
          (fun p : ℤ × ℕ => (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2)).symm
      rw [hcomm]
      have hsum' : Summable (fun p : ℕ × ℤ => (frobWeightCount p.2 p.1 : ℂ) * z ^ p.2 * q ^ p.1) :=
        (Equiv.prodComm ℕ ℤ).summable_iff.mpr hsum
      rw [Summable.tsum_prod' hsum'
        (fun n => hsum'.comp_injective (fun _ _ h => (Prod.mk.inj h).2))]
      apply tsum_congr; intro n
      rw [tsum_eq_sum (s := Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)))]
      intro m hm
      have hgt : 4 * (n + 1 : ℤ) < |m| := by
        rw [Finset.mem_Icc] at hm
        rcases le_or_gt 0 m with h | h
        · rw [abs_of_nonneg h]; omega
        · rw [abs_of_neg h]; omega
      simp [frobWeightCount_eq_zero_of_gt hgt]
    rw [hswap]
    have hsn : Summable (fun n : ℕ =>
        ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
          (frobWeightCount m n : ℂ) * z ^ m * q ^ n) := by
      apply Summable.of_norm
      apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ htot
      intro n
      calc ‖∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
              (frobWeightCount m n : ℂ) * z ^ m * q ^ n‖
          ≤ ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
              ‖(frobWeightCount m n : ℂ) * z ^ m * q ^ n‖ := norm_sum_le _ _
        _ = ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
              (frobWeightCount m n : ℝ) * ‖q‖ ^ n := by
            apply Finset.sum_congr rfl; intro m _
            simp [norm_zpow, norm_pow, hz]
        _ = (frobTotalCount n : ℝ) * ‖q‖ ^ n := by
            rw [← Finset.sum_mul]; congr 1; exact_mod_cast sum_frobWeightCount n
    exact hsn.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1)
  rw [Metric.tendsto_atTop] at hmain_lim ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hmain_lim (ε / 2) (half_pos hε)
  have htail_lim : Filter.Tendsto
      (fun N : ℕ => ∑' n : {n : ℕ // n ∈ (Finset.range (N + 1) : Set ℕ)ᶜ},
        (frobTotalCount n.1 : ℝ) * ‖q‖ ^ n.1)
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto
        (fun N : ℕ => (∑' n : ℕ, (frobTotalCount n : ℝ) * ‖q‖ ^ n) -
          ∑ n ∈ Finset.range (N + 1), (frobTotalCount n : ℝ) * ‖q‖ ^ n)
        Filter.atTop (nhds 0) := by
      rw [← sub_self (∑' n : ℕ, (frobTotalCount n : ℝ) * ‖q‖ ^ n)]
      exact tendsto_const_nhds.sub
        (htot.hasSum.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 1))
    refine h0.congr fun N => ?_
    have hs := htot.sum_add_tsum_compl (s := Finset.range (N + 1))
    linarith
  rw [Metric.tendsto_atTop] at htail_lim
  obtain ⟨N₂, hN₂⟩ := htail_lim (ε / 2) (half_pos hε)
  refine ⟨max N₁ N₂, fun N hN => ?_⟩
  have h1 := hN₁ N (le_trans (le_max_left _ _) hN)
  have h2 := hN₂ N (le_trans (le_max_right _ _) hN)
  let P := (Fin (N + 1) → Fin 5) × (Fin (N + 1) → Fin 5)
  let wt : P → ℕ := fun p =>
    ∑ i : Fin (N + 1), (p.1 i : ℕ) * ((i : ℕ) + 1) +
      ∑ i : Fin (N + 1), (p.2 i : ℕ) * (i : ℕ)
  let deg : P → ℤ := fun p =>
    (∑ i : Fin (N + 1), (p.1 i : ℤ)) - (∑ i : Fin (N + 1), (p.2 i : ℤ))
  have hexpand : (∏ i ∈ Finset.range (N + 1), frobFactor z q i) =
      ∑ p : P, z ^ deg p * q ^ wt p := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp only [frobFactor, Finset.prod_mul_distrib]
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    apply Finset.sum_congr rfl
    rintro ⟨f, g⟩ _
    dsimp [deg, wt]
    simp_rw [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← pow_mul,
      mul_comm _ ((_ : ℕ) + 1), mul_comm _ (_ : ℕ)]
    rw [inv_pow, ← zpow_natCast z, ← zpow_natCast z, ← zpow_neg, zpow_sub₀ hz0, pow_add]
    have hcf : ((∑ i : Fin (N + 1), (f i : ℕ) : ℕ) : ℤ) = ∑ i : Fin (N + 1), (f i : ℤ) := by
      push_cast; rfl
    have hcg : ((∑ i : Fin (N + 1), (g i : ℕ) : ℕ) : ℤ) = ∑ i : Fin (N + 1), (g i : ℤ) := by
      push_cast; rfl
    rw [hcf, hcg, zpow_neg]
    have hq1 : (∏ x : Fin (N + 1), q ^ ((f x : ℕ) * ((x : ℕ) + 1))) =
        q ^ ∑ x : Fin (N + 1), (f x : ℕ) * ((x : ℕ) + 1) := Finset.prod_pow_eq_pow_sum _ _ _
    have hq2 : (∏ x : Fin (N + 1), q ^ ((x : ℕ) * (g x : ℕ))) =
        q ^ ∑ x : Fin (N + 1), (x : ℕ) * (g x : ℕ) := Finset.prod_pow_eq_pow_sum _ _ _
    rw [hq1, hq2, div_eq_mul_inv]
    ring
  have hsplit_P : (∑ p : P, z ^ deg p * q ^ wt p) =
      (∑ p ∈ (Finset.univ : Finset P).filter (fun p => wt p ≤ N), z ^ deg p * q ^ wt p) +
      (∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), z ^ deg p * q ^ wt p) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset P)) (fun p => wt p ≤ N)]
    congr 2; ext p; simp [not_le]
  have hle_part :
      (∑ p ∈ (Finset.univ : Finset P).filter (fun p => wt p ≤ N), z ^ deg p * q ^ wt p) =
      ∑ n ∈ Finset.range (N + 1),
        ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
          (frobWeightCount m n : ℂ) * z ^ m * q ^ n := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := wt) (t := Finset.range (N + 1))
      (fun p hp => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hp).2))]
    apply Finset.sum_congr rfl
    intro n hn
    have hnN : n ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have hdeg_in : ∀ p ∈ ((Finset.univ : Finset P).filter (fun p => wt p ≤ N)).filter
        (fun p => wt p = n), deg p ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp0 := fin_zero_of_weight p hp.2
      have hsum1 : (∑ i : Fin (N + 1), (p.1 i : ℕ)) =
          ∑ i : Fin (n + 1), (p.1 ⟨i.1, by omega⟩ : ℕ) :=
        (fin_restrict_sum hnN p.1 (fun i hi => (hp0 i hi).1)
          (fun x _ => (x : ℕ)) (fun _ => rfl)).symm
      have hsum2 : (∑ i : Fin (N + 1), (p.2 i : ℕ)) =
          ∑ i : Fin (n + 1), (p.2 ⟨i.1, by omega⟩ : ℕ) :=
        (fin_restrict_sum hnN p.2 (fun i hi => (hp0 i hi).2)
          (fun x _ => (x : ℕ)) (fun _ => rfl)).symm
      have hb1 : ∑ i : Fin (N + 1), (p.1 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
        have hnat : ∑ i : Fin (N + 1), (p.1 i : ℕ) ≤ 4 * (n + 1) := by
          rw [hsum1]
          calc ∑ i : Fin (n + 1), (p.1 ⟨i.1, by omega⟩ : ℕ)
              ≤ ∑ _i : Fin (n + 1), 4 := Finset.sum_le_sum fun i _ => by omega
            _ = 4 * (n + 1) := by simp [mul_comm]
        exact_mod_cast hnat
      have hb2 : ∑ i : Fin (N + 1), (p.2 i : ℤ) ≤ 4 * (n + 1 : ℤ) := by
        have hnat : ∑ i : Fin (N + 1), (p.2 i : ℕ) ≤ 4 * (n + 1) := by
          rw [hsum2]
          calc ∑ i : Fin (n + 1), (p.2 ⟨i.1, by omega⟩ : ℕ)
              ≤ ∑ _i : Fin (n + 1), 4 := Finset.sum_le_sum fun i _ => by omega
            _ = 4 * (n + 1) := by simp [mul_comm]
        exact_mod_cast hnat
      have hnn1 : 0 ≤ ∑ i : Fin (N + 1), (p.1 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
      have hnn2 : 0 ≤ ∑ i : Fin (N + 1), (p.2 i : ℤ) := Finset.sum_nonneg fun i _ => by omega
      rw [Finset.mem_Icc]; dsimp [deg]; omega
    rw [← Finset.sum_fiberwise_of_maps_to (g := deg) hdeg_in]
    apply Finset.sum_congr rfl
    intro m _
    have hconst : (∑ p ∈ (((Finset.univ : Finset P).filter (fun p => wt p ≤ N)).filter
        (fun p => wt p = n)).filter (fun p => deg p = m), z ^ deg p * q ^ wt p) =
        ((((((Finset.univ : Finset P).filter (fun p => wt p ≤ N)).filter
          (fun p => wt p = n)).filter (fun p => deg p = m)).card : ℂ)) * z ^ m * q ^ n := by
      rw [Finset.sum_congr rfl (fun p hp => by
        simp only [Finset.mem_filter] at hp
        rw [hp.2, hp.1.2]), Finset.sum_const, nsmul_eq_mul, mul_assoc]
    rw [hconst]
    congr 2
    exact_mod_cast (by
      unfold frobWeightCount
      refine Finset.card_bij
        (fun p _ => (fun i : Fin (n + 1) => p.1 ⟨i.1, by omega⟩,
                     fun i : Fin (n + 1) => p.2 ⟨i.1, by omega⟩))
        ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        have hp0 := fin_zero_of_weight p hp.1.2
        have h1 : (∑ i : Fin (n + 1), (p.1 ⟨i.1, by omega⟩ : ℤ)) =
            ∑ i : Fin (N + 1), (p.1 i : ℤ) := by
          exact_mod_cast fin_restrict_sum hnN p.1 (fun i hi => (hp0 i hi).1)
            (fun x _ => (x : ℕ)) (fun _ => rfl)
        have h2 : (∑ i : Fin (n + 1), (p.2 ⟨i.1, by omega⟩ : ℤ)) =
            ∑ i : Fin (N + 1), (p.2 i : ℤ) := by
          exact_mod_cast fin_restrict_sum hnN p.2 (fun i hi => (hp0 i hi).2)
            (fun x _ => (x : ℕ)) (fun _ => rfl)
        constructor
        · rw [h1, h2]; exact hp.2
        · rw [fin_restrict_sum hnN p.1 (fun i hi => (hp0 i hi).1)
                (fun x k => (x : ℕ) * (k + 1)) (fun _ => by simp),
              fin_restrict_sum hnN p.2 (fun i hi => (hp0 i hi).2)
                (fun x k => (x : ℕ) * k) (fun _ => by simp)]
          exact hp.1.2
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        have h1 := fin_zero_of_weight p₁ hp₁.1.2
        have h2 := fin_zero_of_weight p₂ hp₂.1.2
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
        · by_cases hi : (i : ℕ) < n + 1
          · exact congrFun (congrArg Prod.fst heq) ⟨i.1, hi⟩
          · rw [(h1 i (by omega)).1, (h2 i (by omega)).1]
        · by_cases hi : (i : ℕ) < n + 1
          · exact congrFun (congrArg Prod.snd heq) ⟨i.1, hi⟩
          · rw [(h1 i (by omega)).2, (h2 i (by omega)).2]
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.1 ⟨i.1, h⟩ else 0,
                 fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.2 ⟨i.1, h⟩ else 0), ?_, ?_⟩
        · have hwt' : wt (fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.1 ⟨i.1, h⟩ else 0,
                          fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.2 ⟨i.1, h⟩ else 0) =
              n := by
            dsimp [wt]
            rw [fin_extend_sum hnN p.1 (fun x k => (x : ℕ) * (k + 1)) (fun _ => by simp),
                fin_extend_sum hnN p.2 (fun x k => (x : ℕ) * k) (fun _ => by simp)]
            exact hp.2
          have hdeg' : deg (fun i : Fin (N + 1) => if h : (i : ℕ) < n + 1 then p.1 ⟨i.1, h⟩ else 0,
                            fun i : Fin (N + 1) =>
                              if h : (i : ℕ) < n + 1 then p.2 ⟨i.1, h⟩ else 0) =
              m := by
            dsimp [deg]
            have h1 : (∑ i : Fin (N + 1),
                ((if h : (i : ℕ) < n + 1 then p.1 ⟨i.1, h⟩ else 0 : Fin 5) : ℤ)) =
                ∑ i : Fin (n + 1), (p.1 i : ℤ) := by
              exact_mod_cast fin_extend_sum hnN p.1 (fun x _ => (x : ℕ)) (fun _ => rfl)
            have h2 : (∑ i : Fin (N + 1),
                ((if h : (i : ℕ) < n + 1 then p.2 ⟨i.1, h⟩ else 0 : Fin 5) : ℤ)) =
                ∑ i : Fin (n + 1), (p.2 i : ℤ) := by
              exact_mod_cast fin_extend_sum hnN p.2 (fun x _ => (x : ℕ)) (fun _ => rfl)
            rw [h1, h2]; exact hp.1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨by omega, hwt'⟩, hdeg'⟩
        · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> simp [i.2])
  have hgt_bound : ‖∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p),
      z ^ deg p * q ^ wt p‖ ≤
      ∑' n : {n : ℕ // n ∈ (Finset.range (N + 1) : Set ℕ)ᶜ},
        (frobTotalCount n.1 : ℝ) * ‖q‖ ^ n.1 := by
    calc ‖∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), z ^ deg p * q ^ wt p‖
        ≤ ∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), ‖z ^ deg p * q ^ wt p‖ :=
          norm_sum_le _ _
      _ = ∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), ‖q‖ ^ wt p := by
          apply Finset.sum_congr rfl; intro p _; simp [norm_zpow, norm_pow, hz]
      _ ≤ ∑ n ∈ ((Finset.univ : Finset P).filter (fun p => N < wt p)).image wt,
            (frobTotalCount n : ℝ) * ‖q‖ ^ n := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := wt)
            (fun p hp => Finset.mem_image_of_mem wt hp)]
          apply Finset.sum_le_sum
          intro n hn
          rcases Finset.mem_image.mp hn with ⟨p₀, hp₀, rfl⟩
          have hnN : N < wt p₀ := (Finset.mem_filter.mp hp₀).2
          rw [Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]),
            Finset.sum_const, nsmul_eq_mul]
          gcongr
          have hcard_le : (((Finset.univ : Finset P).filter (fun p => N < wt p)).filter
              (fun p => wt p = wt p₀)).card ≤ frobTotalCount (wt p₀) := by
            unfold frobTotalCount
            refine Finset.card_le_card_of_injOn
              (fun p => (fun i : Fin (wt p₀ + 1) => if h : (i : ℕ) < N + 1 then p.1 ⟨i.1, h⟩ else 0,
                         fun i : Fin (wt p₀ + 1) =>
                           if h : (i : ℕ) < N + 1 then p.2 ⟨i.1, h⟩ else 0))
              ?_ ?_
            · intro p hp
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              rw [fin_extend_sum (le_of_lt hnN) p.1 (fun x k => (x : ℕ) * (k + 1))
                (fun _ => by simp),
                  fin_extend_sum (le_of_lt hnN) p.2 (fun x k => (x : ℕ) * k) (fun _ => by simp)]
              exact hp.2
            · intro p₁ _ p₂ _ heq
              refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
              · have h := congrFun (congrArg Prod.fst heq) ⟨i.1, by omega⟩
                simpa [i.2] using h
              · have h := congrFun (congrArg Prod.snd heq) ⟨i.1, by omega⟩
                simpa [i.2] using h
          exact_mod_cast hcard_le
      _ ≤ ∑' n : {n : ℕ // n ∈ (Finset.range (N + 1) : Set ℕ)ᶜ},
            (frobTotalCount n.1 : ℝ) * ‖q‖ ^ n.1 := by
          let S := ((Finset.univ : Finset P).filter (fun p => N < wt p)).image wt
          have hsub : ∀ n ∈ S, n ∈ (Finset.range (N + 1) : Set ℕ)ᶜ := by
            intro n hn
            rcases Finset.mem_image.mp hn with ⟨p, hp, rfl⟩
            simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
            exact (Finset.mem_filter.mp hp).2
          let S' : Finset {n : ℕ // n ∈ (Finset.range (N + 1) : Set ℕ)ᶜ} :=
            S.attach.map ⟨fun x => ⟨x.1, hsub x.1 x.2⟩, fun x y h =>
              Subtype.ext (by simpa using congrArg Subtype.val h)⟩
          have hEq : (∑ n ∈ S, (frobTotalCount n : ℝ) * ‖q‖ ^ n) =
              ∑ x ∈ S', (frobTotalCount x.1 : ℝ) * ‖q‖ ^ x.1 := by
            rw [Finset.sum_map]
            exact (Finset.sum_attach S (fun n => (frobTotalCount n : ℝ) * ‖q‖ ^ n)).symm
          rw [hEq]
          exact Summable.sum_le_tsum S' (fun x _ => by positivity) (htot.subtype _)
  rw [dist_eq_norm] at h1 h2 ⊢
  rw [sub_zero, Real.norm_of_nonneg (tsum_nonneg fun _ => by positivity)] at h2
  rw [hexpand, hsplit_P, hle_part]
  calc ‖(∑ n ∈ Finset.range (N + 1),
          ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
            (frobWeightCount m n : ℂ) * z ^ m * q ^ n) +
          (∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), z ^ deg p * q ^ wt p) -
          ∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2‖
      = ‖((∑ n ∈ Finset.range (N + 1),
            ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
              (frobWeightCount m n : ℂ) * z ^ m * q ^ n) -
            ∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) +
          (∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), z ^ deg p * q ^ wt p)‖ := by
        congr 1; ring
    _ ≤ ‖(∑ n ∈ Finset.range (N + 1),
            ∑ m ∈ Finset.Icc (-(4 * (n + 1 : ℤ))) (4 * (n + 1 : ℤ)),
              (frobWeightCount m n : ℂ) * z ^ m * q ^ n) -
            ∑' p : ℤ × ℕ, (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2‖ +
          ‖∑ p ∈ (Finset.univ : Finset P).filter (fun p => N < wt p), z ^ deg p * q ^ wt p‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 (lt_of_le_of_lt hgt_bound h2)
    _ = ε := add_halves ε

private lemma euler_pow_four_mul_frob_prod {z q : ℂ} (hz : ‖z‖ = 1) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerFunction q ^ 4 * (∏' i : ℕ, frobFactor z q i) =
      (∑' n : ℤ, jtpTheta q (zeta5 * z)⁻¹ n) *
      (∑' n : ℤ, jtpTheta q (zeta5 ^ 2 * z)⁻¹ n) *
      (∑' n : ℤ, jtpTheta q (zeta5 ^ 3 * z)⁻¹ n) *
      (∑' n : ℤ, jtpTheta q (zeta5 ^ 4 * z)⁻¹ n) := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hj : ∀ r : ℕ, HasProd (jtpHub q (zeta5 ^ r * z)⁻¹)
      (∑' n : ℤ, jtpTheta q (zeta5 ^ r * z)⁻¹ n) := by
    intro r
    have hw : (zeta5 ^ r * z)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero (pow_ne_zero _ zeta5_ne_zero) hz0)
    have hs := jtpHub_hasSum q (zeta5 ^ r * z)⁻¹ hq0 hw hq
    rw [hs.tsum_eq]
    have hm : Multipliable (jtpHub q (zeta5 ^ r * z)⁻¹) :=
      ((hasProd_eulerFunction hq).multipliable.mul (jtpHub_u1 q _ hq)).mul (jtpHub_u2 q _ hq)
    exact hm.hasProd
  have hL : HasProd (fun i : ℕ => (1 - q ^ (i + 1)) ^ 4 * frobFactor z q i)
      (eulerFunction q ^ 4 * (∏' i : ℕ, frobFactor z q i)) :=
    ((hasProd_eulerFunction hq).pow 4).mul (multipliable_frobFactor hq).hasProd
  have hR : HasProd (fun i : ℕ =>
      jtpHub q (zeta5 * z)⁻¹ i * jtpHub q (zeta5 ^ 2 * z)⁻¹ i *
        jtpHub q (zeta5 ^ 3 * z)⁻¹ i * jtpHub q (zeta5 ^ 4 * z)⁻¹ i)
      ((∑' n : ℤ, jtpTheta q (zeta5 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 2 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 3 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 4 * z)⁻¹ n)) := by
    simpa only [pow_one] using (((hj 1).mul (hj 2)).mul (hj 3)).mul (hj 4)
  refine hL.unique (hR.congr_fun fun i => ?_)
  simp only [jtpHub, frobFactor_eq_prod_zeta5, inv_inv]
  ring

private lemma summable_norm_jtpTheta {q w : ℂ} (hw : ‖w‖ = 1) (hq : ‖q‖ < 1) :
    Summable (fun n : ℤ => ‖jtpTheta q w n‖) := by
  have hle : ∀ n : ℤ, ‖jtpTheta q w n‖ ≤ ‖q‖ ^ (n.natAbs * (n.natAbs - 1) / 2) := by
    intro n
    simp only [jtpTheta, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, hw, mul_one]
    have hnn : 0 ≤ jtpTri n := by
      unfold jtpTri
      apply Int.ediv_nonneg _ (by decide)
      rcases le_or_gt 1 n with h | h
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hnat : (n.natAbs * (n.natAbs - 1) / 2 : ℕ) ≤ (jtpTri n).toNat := by
      have h1 : ((n.natAbs * (n.natAbs - 1) / 2 : ℕ) : ℤ) ≤ jtpTri n := by
        unfold jtpTri
        rcases le_or_gt 0 n with hn | hn
        · have habs : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg hn
          rcases eq_or_lt_of_le hn with rfl | hpos
          · simp
          · have hsub : ((n.natAbs - 1 : ℕ) : ℤ) = n - 1 := by omega
            have hmul : ((n.natAbs * (n.natAbs - 1) : ℕ) : ℤ) = n * (n - 1) := by
              rw [Nat.cast_mul, habs, hsub]
            rw [Int.natCast_ediv, hmul]; rfl
        · have habs : (n.natAbs : ℤ) = -n := Int.ofNat_natAbs_of_nonpos hn.le
          have hsub : ((n.natAbs - 1 : ℕ) : ℤ) = -n - 1 := by omega
          have hmul : ((n.natAbs * (n.natAbs - 1) : ℕ) : ℤ) = (-n) * (-n - 1) := by
            rw [Nat.cast_mul, habs, hsub]
          have hle2 : (-n) * (-n - 1) ≤ n * (n - 1) := by nlinarith
          rw [Int.natCast_ediv, hmul]
          exact Int.ediv_le_ediv (by decide) hle2
      rw [← Int.ofNat_le, Int.toNat_of_nonneg hnn]
      exact h1
    have hqpow : ‖q‖ ^ jtpTri n = ‖q‖ ^ (jtpTri n).toNat := by
      rw [← zpow_natCast ‖q‖, Int.toNat_of_nonneg hnn]
    rw [hqpow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le hnat
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun k : ℕ => ‖q‖ ^ (k * (k - 1) / 2)) := by
    rw [← summable_nat_add_iff 2]
    apply Summable.of_nonneg_of_le (fun _ => pow_nonneg (norm_nonneg q) _) _
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
    intro k
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    have hsub : k + 2 - 1 = k + 1 := by omega
    rw [hsub]
    have h2 : 2 * k ≤ (k + 2) * (k + 1) := by nlinarith
    omega
  refine ⟨?_, ?_⟩
  · simpa using hnat
  · simpa using hnat

private noncomputable def quadTerm (q : ℂ) (p : ℤ × ℤ × ℤ × ℤ) : ℂ :=
  (-1 : ℂ) ^ (p.1 + p.2.1 + p.2.2.1 + p.2.2.2) *
    q ^ (jtpTri p.1 + jtpTri p.2.1 + jtpTri p.2.2.1 + jtpTri p.2.2.2) *
    zeta5 ^ (-(p.1 + 2 * p.2.1 + 3 * p.2.2.1 + 4 * p.2.2.2))

private lemma summable_norm_quadTerm {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    Summable (fun p : ℤ × ℤ × ℤ × ℤ => ‖quadTerm q p‖) := by
  have h1 := summable_norm_jtpTheta (w := 1) (by simp) hq
  have hprod := (h1.mul_of_nonneg h1 (fun _ => norm_nonneg _)
    (fun _ => norm_nonneg _)).mul_of_nonneg
    (h1.mul_of_nonneg h1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _))
    (fun _ => by positivity) (fun _ => by positivity)
  let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ × ℤ :=
    { toFun := fun x => (x.1.1, x.1.2, x.2.1, x.2.2)
      invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
      left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, _, _, _⟩ => rfl }
  have hprod' := e.symm.summable_iff.mpr hprod
  refine hprod'.congr fun p => ?_
  dsimp [e, quadTerm, jtpTheta]
  have hnq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, mul_one,
    norm_zeta5, zpow_add₀ hnq0]
  ring

private lemma quad_sum_eq_S0 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerFunction q ^ 4 * (∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) =
      ∑' p : {p : ℤ × ℤ × ℤ × ℤ // -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2) = 0}, quadTerm q p.1 := by
  let a : ℤ → ℂ := fun m =>
    eulerFunction q ^ 4 * ∑' n : ℕ, (frobWeightCount m n : ℂ) * q ^ n
  let S (m : ℤ) := {p : ℤ × ℤ × ℤ × ℤ // -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2) = m}
  let b : ℤ → ℂ := fun m => ∑' p : S m, quadTerm q p.1
  have hT_abs := summable_norm_quadTerm hq0 hq
  have ha_abs : Summable (fun m => ‖a m‖) := by
    have hfw := summable_frobWeightCount hq
    have hm : Summable (fun m : ℤ => ∑' n : ℕ, (frobWeightCount m n : ℝ) * ‖q‖ ^ n) :=
      (summable_prod_of_nonneg (fun p : ℤ × ℕ => by positivity)).mp hfw |>.2
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hm.mul_left ‖eulerFunction q ^ 4‖)
    intro m
    dsimp [a]
    rw [norm_mul]
    gcongr
    calc ‖∑' n : ℕ, (frobWeightCount m n : ℂ) * q ^ n‖
        ≤ ∑' n : ℕ, ‖(frobWeightCount m n : ℂ) * q ^ n‖ :=
          norm_tsum_le_tsum_norm (by
            have h1 := ((summable_prod_of_nonneg (fun p : ℤ × ℕ => by positivity)).mp hfw).1 m
            convert h1 using 1; ext n; simp [norm_pow])
      _ = ∑' n : ℕ, (frobWeightCount m n : ℝ) * ‖q‖ ^ n := by
          apply tsum_congr; intro n; simp [norm_pow]
  have hb_abs : Summable (fun m => ‖b m‖) := by
    have hfib : Summable (fun m : ℤ => ∑' p : S m, ‖quadTerm q p.1‖) := by
      have heq := (Equiv.sigmaFiberEquiv (fun p : ℤ × ℤ × ℤ × ℤ =>
        -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2))).summable_iff.mpr hT_abs
      exact (summable_sigma_of_nonneg (fun _ => norm_nonneg _)).mp heq |>.2
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hfib
    intro m
    exact norm_tsum_le_tsum_norm (hT_abs.subtype _)
  have heq : ∀ z : ℂ, ‖z‖ = 1 → (∑' m : ℤ, a m * z ^ m) = ∑' m : ℤ, b m * z ^ m := by
    intro z hz
    have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
    have hL : (∑' m : ℤ, a m * z ^ m) = eulerFunction q ^ 4 * (∏' i : ℕ, frobFactor z q i) := by
      have hs := hasSum_frobWeightCount_prod hz hq
      have hsum_prod :
          Summable (fun p : ℤ × ℕ => (frobWeightCount p.1 p.2 : ℂ) * z ^ p.1 * q ^ p.2) :=
        hs.summable
      rw [← hs.tsum_eq, Summable.tsum_prod' hsum_prod
        (fun m => hsum_prod.comp_injective (fun _ _ h => (Prod.mk.inj h).2)), ← tsum_mul_left]
      apply tsum_congr; intro m
      dsimp [a]
      rw [mul_assoc, ← tsum_mul_right]
      congr 1
      apply tsum_congr; intro n; ring
    have hR : (∑' m : ℤ, b m * z ^ m) =
        (∑' n : ℤ, jtpTheta q (zeta5 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 2 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 3 * z)⁻¹ n) *
        (∑' n : ℤ, jtpTheta q (zeta5 ^ 4 * z)⁻¹ n) := by
      have hs1 : Summable (fun n : ℤ => ‖jtpTheta q (zeta5 * z)⁻¹ n‖) :=
        summable_norm_jtpTheta (by simp [norm_zeta5, hz]) hq
      have hs2 : Summable (fun n : ℤ => ‖jtpTheta q (zeta5 ^ 2 * z)⁻¹ n‖) :=
        summable_norm_jtpTheta (by simp [norm_zeta5, hz]) hq
      have hs3 : Summable (fun n : ℤ => ‖jtpTheta q (zeta5 ^ 3 * z)⁻¹ n‖) :=
        summable_norm_jtpTheta (by simp [norm_zeta5, hz]) hq
      have hs4 : Summable (fun n : ℤ => ‖jtpTheta q (zeta5 ^ 4 * z)⁻¹ n‖) :=
        summable_norm_jtpTheta (by simp [norm_zeta5, hz]) hq
      have hmul12 := tsum_mul_tsum_of_summable_norm hs1 hs2
      have hmul34 := tsum_mul_tsum_of_summable_norm hs3 hs4
      have hs12 : Summable (fun p : ℤ × ℤ =>
          ‖jtpTheta q (zeta5 * z)⁻¹ p.1 * jtpTheta q (zeta5 ^ 2 * z)⁻¹ p.2‖) := by
        simpa only [norm_mul] using
          hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hs34 : Summable (fun p : ℤ × ℤ =>
          ‖jtpTheta q (zeta5 ^ 3 * z)⁻¹ p.1 * jtpTheta q (zeta5 ^ 4 * z)⁻¹ p.2‖) := by
        simpa only [norm_mul] using
          hs3.mul_of_nonneg hs4 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hmul1234 := tsum_mul_tsum_of_summable_norm hs12 hs34
      rw [mul_assoc, hmul12, hmul34, hmul1234]
      let e : (ℤ × ℤ) × (ℤ × ℤ) ≃ ℤ × ℤ × ℤ × ℤ :=
        { toFun := fun x => (x.1.1, x.1.2, x.2.1, x.2.2)
          invFun := fun x => ((x.1, x.2.1), (x.2.2.1, x.2.2.2))
          left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, _, _, _⟩ => rfl }
      rw [← e.symm.tsum_eq]
      have hterm : ∀ p : ℤ × ℤ × ℤ × ℤ,
          (jtpTheta q (zeta5 * z)⁻¹ p.1 * jtpTheta q (zeta5 ^ 2 * z)⁻¹ p.2.1) *
            (jtpTheta q (zeta5 ^ 3 * z)⁻¹ p.2.2.1 * jtpTheta q (zeta5 ^ 4 * z)⁻¹ p.2.2.2) =
            quadTerm q p * z ^ (-(p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) := by
        rintro ⟨n1, n2, n3, n4⟩
        dsimp [jtpTheta, quadTerm]
        have hneg1 : (-1 : ℂ) ≠ 0 := by norm_num
        have hz2 : (zeta5 ^ 2)⁻¹ ^ n2 = zeta5 ^ (-(2 * n2)) := by
          rw [inv_zpow, ← zpow_neg, ← zpow_natCast zeta5, ← zpow_mul]; congr 1; ring
        have hz3 : (zeta5 ^ 3)⁻¹ ^ n3 = zeta5 ^ (-(3 * n3)) := by
          rw [inv_zpow, ← zpow_neg, ← zpow_natCast zeta5, ← zpow_mul]; congr 1; ring
        have hz4 : (zeta5 ^ 4)⁻¹ ^ n4 = zeta5 ^ (-(4 * n4)) := by
          rw [inv_zpow, ← zpow_neg, ← zpow_natCast zeta5, ← zpow_mul]; congr 1; ring
        simp only [mul_inv, mul_zpow, hz2, hz3, hz4, inv_zpow, ← zpow_neg, zpow_add₀ hq0,
          zpow_add₀ hneg1, neg_add, zpow_add₀ zeta5_ne_zero, zpow_add₀ hz0]
        ring
      have hrewrite : (∑' p : ℤ × ℤ × ℤ × ℤ,
          (jtpTheta q (zeta5 * z)⁻¹ p.1 * jtpTheta q (zeta5 ^ 2 * z)⁻¹ p.2.1) *
            (jtpTheta q (zeta5 ^ 3 * z)⁻¹ p.2.2.1 * jtpTheta q (zeta5 ^ 4 * z)⁻¹ p.2.2.2)) =
          ∑' p : ℤ × ℤ × ℤ × ℤ, quadTerm q p * z ^ (-(p.1 + p.2.1 + p.2.2.1 + p.2.2.2)) :=
        tsum_congr hterm
      dsimp [e]
      rw [hrewrite]
      have hTz : Summable (fun p : ℤ × ℤ × ℤ × ℤ =>
          quadTerm q p * z ^ (-(p.1 + p.2.1 + p.2.2.1 + p.2.2.2))) := by
        apply Summable.of_norm
        simpa [norm_mul, norm_zpow, hz] using hT_abs
      let g : ℤ × ℤ × ℤ × ℤ → ℤ := fun p => -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2)
      have hfib : (∑' m : ℤ, ∑' p : {p // g p = m}, quadTerm q p.1 * z ^ g p.1) =
          ∑' p : ℤ × ℤ × ℤ × ℤ, quadTerm q p * z ^ g p := by
        have h1 := (Equiv.sigmaFiberEquiv g).hasSum_iff.mpr hTz.hasSum
        exact (h1.sigma (fun m => (hTz.subtype _).hasSum)).tsum_eq
      rw [← hfib]
      apply tsum_congr; intro m
      dsimp [b, g]
      rw [← tsum_mul_right]
      apply tsum_congr; rintro ⟨p, hp⟩
      dsimp at hp ⊢
      rw [hp]
    rw [hL, hR, euler_pow_four_mul_frob_prod hz hq0 hq]
  have h0 := laurent_coeff_zero_eq ha_abs hb_abs heq
  dsimp [a, b] at h0
  simpa only [frobWeightCount_zero] using h0

private lemma quad_sum_eq_even_add_odd {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    eulerFunction q ^ 4 * (∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) =
      (∑' A : ℤ, q ^ (2 * (A * A))) *
        (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * B)) *
        (∑' C : ℤ, zeta5 ^ C * q ^ (C * C)) +
      q * zeta5 ^ 2 * (∑' A : ℤ, q ^ (2 * (A * (A + 1)))) *
        (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * (B + 1))) *
        (∑' C : ℤ, zeta5 ^ C * q ^ (C * (C + 1))) := by
  rw [quad_sum_eq_S0 hq0 hq]
  let S0 := {p : ℤ × ℤ × ℤ × ℤ // -(p.1 + p.2.1 + p.2.2.1 + p.2.2.2) = 0}
  let e0 : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) ≃ S0 :=
    { toFun := Sum.elim
        (fun ⟨A, B, C⟩ => ⟨(A + B, -A + C, -A - C, A - B), by ring⟩)
        (fun ⟨A, B, C⟩ => ⟨(A + B + 1, -A + C, -A - C - 1, A - B), by ring⟩)
      invFun := fun ⟨⟨n1, n2, n3, n4⟩, h⟩ =>
        if (n1 + n4) % 2 = 0 then
          .inl ((n1 + n4) / 2, (n1 - n4) / 2, (n2 - n3) / 2)
        else
          .inr ((n1 + n4 - 1) / 2, (n1 - n4 - 1) / 2, (n2 - n3 - 1) / 2)
      left_inv := by
        rintro (⟨A, B, C⟩ | ⟨A, B, C⟩)
        · dsimp
          rw [ite_eq_left (by omega)]
          simp only [Sum.inl.injEq, Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
        · dsimp
          rw [ite_eq_right (by omega)]
          simp only [Sum.inr.injEq, Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega⟩
      right_inv := by
        rintro ⟨⟨n1, n2, n3, n4⟩, h⟩
        dsimp at h
        have h0 : n1 + n2 + n3 + n4 = 0 := by omega
        dsimp
        split_ifs with hp
        · apply Subtype.ext; dsimp; simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega, by omega⟩
        · apply Subtype.ext; dsimp; simp only [Prod.mk.injEq]
          exact ⟨by omega, by omega, by omega, by omega⟩ }
  have hS0 : Summable (fun p : S0 => quadTerm q p.1) :=
    (Summable.of_norm (summable_norm_quadTerm hq0 hq)).subtype _
  rw [← e0.tsum_eq]
  have hSum : Summable (fun x : (ℤ × ℤ × ℤ) ⊕ (ℤ × ℤ × ℤ) => quadTerm q (e0 x).1) :=
    e0.summable_iff.mpr hS0
  rw [Summable.tsum_sum (hSum.comp_injective Sum.inl_injective)
    (hSum.comp_injective Sum.inr_injective)]
  congr 1
  · -- Even branch
    have hE : ∀ x : ℤ × ℤ × ℤ, quadTerm q (e0 (.inl x)).1 =
        q ^ (2 * (x.1 * x.1)) * ((zeta5 ^ 3) ^ x.2.1 * q ^ (x.2.1 * x.2.1)) *
          (zeta5 ^ x.2.2 * q ^ (x.2.2 * x.2.2)) := by
      rintro ⟨A, B, C⟩
      dsimp [e0, quadTerm]
      have hsum0 : (A + B) + (-A + C) + (-A - C) + (A - B) = 0 := by ring
      have htri : jtpTri (A + B) + jtpTri (-A + C) + jtpTri (-A - C) + jtpTri (A - B) =
          2 * (A * A) + B * B + C * C := by
        have ht : ∀ n : ℤ, 2 * jtpTri n = n * (n - 1) := fun n => by
          unfold jtpTri
          rw [mul_comm]
          exact Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
        linarith [ht (A + B), ht (-A + C), ht (-A - C), ht (A - B)]
      have hzeta : -((A + B) + 2 * (-A + C) + 3 * (-A - C) + 4 * (A - B)) = 3 * B + C := by ring
      rw [hsum0, zpow_zero, one_mul, hzeta, htri,
        zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ zeta5_ne_zero]
      have hz3 : zeta5 ^ (3 * B) = (zeta5 ^ 3) ^ B := by
        rw [← zpow_natCast zeta5, ← zpow_mul]; rfl
      rw [hz3]
      ring
    simp_rw [hE]
    have hA : Summable (fun A : ℤ => ‖q ^ (2 * (A * A))‖) := by
      have h1 := (jacobi_triple_product 1 (q ^ 2) one_ne_zero (norm_sq_lt hq)).1
      refine h1.norm.congr fun A => ?_
      simp only [one_zpow, one_mul, norm_zpow, ← zpow_natCast,
        Int.toNat_of_nonneg (mul_self_nonneg A), ← zpow_mul]
      rfl
    have hB : Summable (fun B : ℤ => ‖(zeta5 ^ 3) ^ B * q ^ (B * B)‖) := by
      have h1 := (jacobi_triple_product (zeta5 ^ 3) q (pow_ne_zero 3 zeta5_ne_zero) hq).1
      refine h1.norm.congr fun B => ?_
      simp only [norm_mul, norm_zpow, norm_zeta5, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg B)]
    have hC : Summable (fun C : ℤ => ‖zeta5 ^ C * q ^ (C * C)‖) := by
      have h1 := (jacobi_triple_product zeta5 q zeta5_ne_zero hq).1
      refine h1.norm.congr fun C => ?_
      simp only [norm_mul, norm_zpow, norm_zeta5, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg C)]
    have hBC : Summable (fun p : ℤ × ℤ =>
        ‖((zeta5 ^ 3) ^ p.1 * q ^ (p.1 * p.1)) * (zeta5 ^ p.2 * q ^ (p.2 * p.2))‖) := by
      simpa only [norm_mul] using
        hB.mul_of_nonneg hC (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    rw [mul_assoc (∑' A : ℤ, q ^ (2 * (A * A))),
      tsum_mul_tsum_of_summable_norm hB hC, tsum_mul_tsum_of_summable_norm hA hBC]
    apply tsum_congr; rintro ⟨A, B, C⟩; ring
  · -- Odd branch
    have hO : ∀ x : ℤ × ℤ × ℤ, quadTerm q (e0 (.inr x)).1 =
        q * zeta5 ^ 2 * (q ^ (2 * (x.1 * (x.1 + 1))) *
          (((zeta5 ^ 3) ^ x.2.1 * q ^ (x.2.1 * (x.2.1 + 1))) *
            (zeta5 ^ x.2.2 * q ^ (x.2.2 * (x.2.2 + 1))))) := by
      rintro ⟨A, B, C⟩
      dsimp [e0, quadTerm]
      have hsum0 : (A + B + 1) + (-A + C) + (-A - C - 1) + (A - B) = 0 := by ring
      have htri : jtpTri (A + B + 1) + jtpTri (-A + C) + jtpTri (-A - C - 1) + jtpTri (A - B) =
          1 + 2 * (A * (A + 1)) + B * (B + 1) + C * (C + 1) := by
        have ht : ∀ n : ℤ, 2 * jtpTri n = n * (n - 1) := fun n => by
          unfold jtpTri
          rw [mul_comm]
          exact Int.ediv_mul_cancel (Int.even_mul_pred_self n).two_dvd
        linarith [ht (A + B + 1), ht (-A + C), ht (-A - C - 1), ht (A - B)]
      have hzeta : -((A + B + 1) + 2 * (-A + C) + 3 * (-A - C - 1) + 4 * (A - B)) =
          2 + 3 * B + C := by ring
      rw [hsum0, zpow_zero, one_mul, hzeta, htri,
        zpow_add₀ hq0, zpow_add₀ hq0, zpow_add₀ hq0, zpow_one,
        zpow_add₀ zeta5_ne_zero, zpow_add₀ zeta5_ne_zero,
        show (zeta5 ^ (2 : ℤ)) = zeta5 ^ 2 by rfl]
      have hz3 : zeta5 ^ (3 * B) = (zeta5 ^ 3) ^ B := by
        rw [← zpow_natCast zeta5, ← zpow_mul]; rfl
      rw [hz3]
      ring
    simp_rw [hO, tsum_mul_left]
    have hA : Summable (fun A : ℤ => ‖q ^ (2 * (A * (A + 1)))‖) := by
      have h1 := (jacobi_triple_product (q ^ 2) (q ^ 2) (pow_ne_zero 2 hq0) (norm_sq_lt hq)).1
      refine h1.norm.congr fun A => ?_
      have hnq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
      simp only [norm_mul, norm_zpow, ← zpow_natCast,
        Int.toNat_of_nonneg (mul_self_nonneg A), ← zpow_mul, ← zpow_add₀ hnq0]
      congr 1; ring
    have hB : Summable (fun B : ℤ => ‖(zeta5 ^ 3) ^ B * q ^ (B * (B + 1))‖) := by
      have h1 := (jacobi_triple_product (zeta5 ^ 3 * q) q
        (mul_ne_zero (pow_ne_zero 3 zeta5_ne_zero) hq0) hq).1
      refine h1.norm.congr fun B => ?_
      have hnq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
      simp only [mul_zpow, norm_mul, norm_zpow, norm_zeta5, one_zpow,
        one_mul, ← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg B), ← zpow_add₀ hnq0]
      congr 1; ring
    have hC : Summable (fun C : ℤ => ‖zeta5 ^ C * q ^ (C * (C + 1))‖) := by
      have h1 := (jacobi_triple_product (zeta5 * q) q (mul_ne_zero zeta5_ne_zero hq0) hq).1
      refine h1.norm.congr fun C => ?_
      have hnq0 : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq0
      simp only [mul_zpow, norm_mul, norm_zpow, norm_zeta5, one_zpow, one_mul,
        ← zpow_natCast, Int.toNat_of_nonneg (mul_self_nonneg C), ← zpow_add₀ hnq0]
      congr 1; ring
    have hBC : Summable (fun p : ℤ × ℤ =>
        ‖((zeta5 ^ 3) ^ p.1 * q ^ (p.1 * (p.1 + 1))) * (zeta5 ^ p.2 * q ^ (p.2 * (p.2 + 1)))‖) := by
      simpa only [norm_mul] using
        hB.mul_of_nonneg hC (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    have hmul3 : (∑' A : ℤ, q ^ (2 * (A * (A + 1)))) *
        (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * (B + 1))) *
        (∑' C : ℤ, zeta5 ^ C * q ^ (C * (C + 1))) =
        ∑' x : ℤ × ℤ × ℤ, q ^ (2 * (x.1 * (x.1 + 1))) *
          (((zeta5 ^ 3) ^ x.2.1 * q ^ (x.2.1 * (x.2.1 + 1))) *
            (zeta5 ^ x.2.2 * q ^ (x.2.2 * (x.2.2 + 1)))) := by
      rw [mul_assoc, tsum_mul_tsum_of_summable_norm hB hC, tsum_mul_tsum_of_summable_norm hA hBC]
    rw [← hmul3]
    ring

private lemma prod_one_add_zeta5_odd {q : ℂ} (hq : ‖q‖ < 1) :
    (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * B)) * (∑' C : ℤ, zeta5 ^ C * q ^ (C * C)) =
      E q 1 * E q 4 * E q 10 ^ 2 / (E q 5 * E q 20) := by
  have hm : ∀ r : ℕ, Multipliable (fun n : ℕ => 1 + zeta5 ^ r * q ^ (2 * n + 1)) := by
    intro r
    apply multipliable_one_add_of_summable
    have hgeo := (summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) (norm_sq_lt hq)).mul_right ‖q‖
    refine hgeo.congr fun n => ?_
    simp [norm_zeta5, pow_add, pow_mul, norm_pow]
  have hinv3 : (zeta5 ^ 3)⁻¹ = zeta5 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, zeta5_pow_five])
  have hinv1 : zeta5⁻¹ = zeta5 ^ 4 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', zeta5_pow_five])
  have hB := jacobi_hasSum (pow_ne_zero 3 zeta5_ne_zero) hq (hm 3).hasProd
    (by simpa only [hinv3] using (hm 2).hasProd)
  have hC := jacobi_hasSum zeta5_ne_zero hq (by simpa only [pow_one] using (hm 1).hasProd)
    (by simpa only [hinv1] using (hm 4).hasProd)
  rw [hB.tsum_eq, hC.tsum_eq]
  have hprod4 : HasProd
      (fun n : ℕ => (1 + zeta5 * q ^ (2 * n + 1)) * (1 + zeta5 ^ 2 * q ^ (2 * n + 1)) *
        (1 + zeta5 ^ 3 * q ^ (2 * n + 1)) * (1 + zeta5 ^ 4 * q ^ (2 * n + 1)))
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 1)))) := by
    simpa only [pow_one] using
      (((hm 1).hasProd.mul (hm 2).hasProd).mul (hm 3).hasProd).mul (hm 4).hasProd
  have hq5 : ‖q ^ 5‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h5 := (odd_plus_prod hq5).congr_fun (g := fun n : ℕ => 1 + (q ^ (2 * n + 1)) ^ 5)
    fun n => by rw [← pow_mul, ← pow_mul, mul_comm]
  have hmul := (odd_plus_prod hq).mul hprod4
  have heq : ((E q 2 / E q 1) / (E q 4 / E q 2)) *
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 1)))) =
      ((E q 10 / E q 5) / (E q 20 / E q 10)) := by
    have h := hmul.unique (h5.congr_fun fun n => one_add_pow_five_eq (q ^ (2 * n + 1)))
    simpa only [E, pow_one, ← pow_mul, Nat.reduceMul] using h
  have hE1 := E_ne hq 1
  have hE2 := E_ne hq 2
  have hE4 := E_ne hq 4
  have hE5 := E_ne hq 5
  have hE10 := E_ne hq 10
  have hE20 := E_ne hq 20
  have hprod_eq : (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 1))) *
      (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 1))) *
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 1)))) =
      (E q 1 * E q 4 * E q 10 ^ 2) / (E q 2 ^ 2 * E q 5 * E q 20) := by
    linear_combination (norm := (field_simp; ring))
      (E q 1 * E q 4 / E q 2 ^ 2) * heq
  dsimp [E] at hprod_eq ⊢
  rw [pow_one] at hprod_eq ⊢
  calc eulerFunction (q ^ 2) * (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 1))) *
        (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 1))) *
        (eulerFunction (q ^ 2) * (∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 1))) *
          (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 1))))
      = eulerFunction (q ^ 2) ^ 2 *
          ((∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 1))) *
            (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 1))) *
            ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 1))) *
              (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 1))))) := by ring
    _ = eulerFunction (q ^ 2) ^ 2 *
          ((eulerFunction q * eulerFunction (q ^ 4) * eulerFunction (q ^ 10) ^ 2) /
            (eulerFunction (q ^ 2) ^ 2 * eulerFunction (q ^ 5) * eulerFunction (q ^ 20))) := by
        rw [hprod_eq]
    _ = eulerFunction q * eulerFunction (q ^ 4) * eulerFunction (q ^ 10) ^ 2 /
          (eulerFunction (q ^ 5) * eulerFunction (q ^ 20)) := by
        field_simp [hE2]

private lemma prod_one_add_zeta5_even {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    zeta5 ^ 2 * (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * (B + 1))) *
        (∑' C : ℤ, zeta5 ^ C * q ^ (C * (C + 1))) =
      -(E q 2 ^ 3 * E q 20 / (E q 4 * E q 10)) := by
  have hm : ∀ r : ℕ, Multipliable (fun n : ℕ => 1 + zeta5 ^ r * q ^ (2 * n + 2)) := by
    intro r
    apply multipliable_one_add_of_summable
    have hgeo :=
      (summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) (norm_sq_lt hq)).mul_right ‖q ^ 2‖
    refine hgeo.congr fun n => ?_
    simp [norm_zeta5, pow_add, pow_mul, norm_pow]
  have hshift : ∀ r : ℕ,
      HasProd (fun n : ℕ => 1 + zeta5 ^ r * q ^ (2 * n))
        ((1 + zeta5 ^ r) * ∏' n : ℕ, (1 + zeta5 ^ r * q ^ (2 * n + 2))) := by
    intro r
    have hmul0 : Multipliable (fun n : ℕ => 1 + zeta5 ^ r * q ^ (2 * n)) := by
      apply multipliable_one_add_of_summable
      have hgeo := summable_geometric_of_lt_one (norm_nonneg (q ^ 2)) (norm_sq_lt hq)
      refine hgeo.congr fun n => ?_
      simp [norm_zeta5, pow_mul, norm_pow]
    have ht1 :
        Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), (1 + zeta5 ^ r * q ^ (2 * n)))
        Filter.atTop (nhds (∏' n : ℕ, (1 + zeta5 ^ r * q ^ (2 * n)))) :=
      hmul0.hasProd.tendsto_prod_nat.comp (Filter.tendsto_add_atTop_nat 1)
    have ht2 :
        Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range (N + 1), (1 + zeta5 ^ r * q ^ (2 * n)))
        Filter.atTop (nhds ((1 + zeta5 ^ r) * ∏' n : ℕ, (1 + zeta5 ^ r * q ^ (2 * n + 2)))) := by
      have h := ((hm r).hasProd.tendsto_prod_nat).const_mul (1 + zeta5 ^ r)
      refine h.congr fun N => ?_
      rw [Finset.prod_range_succ']
      simp only [mul_zero, pow_zero, mul_one, mul_comm (1 + zeta5 ^ r)]
      rfl
    rw [← tendsto_nhds_unique ht1 ht2]
    exact hmul0.hasProd
  have hinv3 : (zeta5 ^ 3)⁻¹ = zeta5 ^ 2 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_add, zeta5_pow_five])
  have hinv1 : zeta5⁻¹ = zeta5 ^ 4 :=
    inv_eq_of_mul_eq_one_right (by rw [← pow_succ', zeta5_pow_five])
  have hB_raw := jacobi_hasSum (mul_ne_zero (pow_ne_zero 3 zeta5_ne_zero) hq0) hq
    ((hm 3).hasProd.congr_fun fun n => by
      have : zeta5 ^ 3 * q * q ^ (2 * n + 1) = zeta5 ^ 3 * q ^ (2 * n + 2) := by
        rw [mul_assoc, ← pow_succ']
      rw [this])
    ((hshift 2).congr_fun fun n => by
      have : (zeta5 ^ 3 * q)⁻¹ * q ^ (2 * n + 1) = zeta5 ^ 2 * q ^ (2 * n) := by
        rw [mul_inv, hinv3, pow_succ]
        field_simp [hq0]
        ring
      rw [this])
  have hC_raw := jacobi_hasSum (mul_ne_zero zeta5_ne_zero hq0) hq
    ((hm 1).hasProd.congr_fun fun n => by
      have : zeta5 * q * q ^ (2 * n + 1) = zeta5 ^ 1 * q ^ (2 * n + 2) := by
        rw [pow_one, mul_assoc, ← pow_succ']
      rw [this])
    ((hshift 4).congr_fun fun n => by
      have : (zeta5 * q)⁻¹ * q ^ (2 * n + 1) = zeta5 ^ 4 * q ^ (2 * n) := by
        rw [mul_inv, hinv1, pow_succ]
        field_simp [hq0]
        ring
      rw [this])
  have hB : (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * (B + 1))) =
      E q 2 * (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
        ((1 + zeta5 ^ 2) * ∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2))) := by
    rw [← hB_raw.tsum_eq]
    apply tsum_congr; intro B
    rw [mul_zpow, mul_assoc, ← zpow_add₀ hq0]
    congr 2; ring
  have hC : (∑' C : ℤ, zeta5 ^ C * q ^ (C * (C + 1))) =
      E q 2 * (∏' n : ℕ, (1 + zeta5 ^ 1 * q ^ (2 * n + 2))) *
        ((1 + zeta5 ^ 4) * ∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2))) := by
    rw [← hC_raw.tsum_eq]
    apply tsum_congr; intro C
    rw [mul_zpow, mul_assoc, ← zpow_add₀ hq0]
    congr 2; ring
  rw [hB, hC]
  have hpref : zeta5 ^ 2 * (1 + zeta5 ^ 2) * (1 + zeta5 ^ 4) = -1 := by
    have h5 := zeta5_pow_five
    have h6 : zeta5 ^ 6 = zeta5 := by rw [pow_succ, h5, one_mul]
    have h8 : zeta5 ^ 8 = zeta5 ^ 3 := by
      rw [show (8 : ℕ) = 5 + 3 by decide, pow_add, h5, one_mul]
    have hs := zeta5_sum_eq_zero
    have hexp : zeta5 ^ 2 * (1 + zeta5 ^ 2) * (1 + zeta5 ^ 4) =
        zeta5 ^ 2 + zeta5 ^ 4 + zeta5 ^ 6 + zeta5 ^ 8 := by ring
    rw [hexp, h6, h8]
    linear_combination hs
  have hprod4 : HasProd
      (fun n : ℕ => (1 + zeta5 * q ^ (2 * n + 2)) * (1 + zeta5 ^ 2 * q ^ (2 * n + 2)) *
        (1 + zeta5 ^ 3 * q ^ (2 * n + 2)) * (1 + zeta5 ^ 4 * q ^ (2 * n + 2)))
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2)))) := by
    simpa only [pow_one] using
      (((hm 1).hasProd.mul (hm 2).hasProd).mul (hm 3).hasProd).mul (hm 4).hasProd
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt hq
  have hq10 : ‖q ^ 10‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have h10 := (plus_prod hq10).congr_fun (g := fun n : ℕ => 1 + (q ^ (2 * n + 2)) ^ 5)
    fun n => by rw [← pow_mul, ← pow_mul]; congr 2; ring
  have h2 := (plus_prod hq2).congr_fun (g := fun n : ℕ => 1 + q ^ (2 * n + 2))
    fun n => by rw [← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]
  have hmul := h2.mul hprod4
  have heq : (E q 4 / E q 2) *
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2)))) =
      (E q 20 / E q 10) := by
    have h := hmul.unique (h10.congr_fun fun n => one_add_pow_five_eq (q ^ (2 * n + 2)))
    simpa only [E, ← pow_mul, Nat.reduceMul] using h
  have hE2 := E_ne hq 2
  have hE4 := E_ne hq 4
  have hE10 := E_ne hq 10
  have hprod_eq : (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
      (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2))) *
      ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 2))) *
        (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2)))) =
      (E q 2 * E q 20) / (E q 4 * E q 10) := by
    linear_combination (norm := (field_simp; ring)) (E q 2 / E q 4) * heq
  calc zeta5 ^ 2 * (E q 2 * (∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
          ((1 + zeta5 ^ 2) * ∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2)))) *
        (E q 2 * (∏' n : ℕ, (1 + zeta5 ^ 1 * q ^ (2 * n + 2))) *
          ((1 + zeta5 ^ 4) * ∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2))))
      = (zeta5 ^ 2 * (1 + zeta5 ^ 2) * (1 + zeta5 ^ 4)) * E q 2 ^ 2 *
          ((∏' n : ℕ, (1 + zeta5 ^ 3 * q ^ (2 * n + 2))) *
            (∏' n : ℕ, (1 + zeta5 ^ 2 * q ^ (2 * n + 2))) *
            ((∏' n : ℕ, (1 + zeta5 * q ^ (2 * n + 2))) *
              (∏' n : ℕ, (1 + zeta5 ^ 4 * q ^ (2 * n + 2))))) := by
        simp only [pow_one]; ring
    _ = -1 * E q 2 ^ 2 * ((E q 2 * E q 20) / (E q 4 * E q 10)) := by rw [hpref, hprod_eq]
    _ = -(E q 2 ^ 3 * E q 20 / (E q 4 * E q 10)) := by ring

private lemma analytic_frob_genfun {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    E q 1 ^ 4 * E q 2 ^ 2 * E q 4 ^ 2 * E q 5 * E q 8 ^ 2 * E q 10 * E q 20 *
        (∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) =
      E q 1 * E q 4 ^ 8 * E q 10 ^ 3 - 2 * q * E q 2 ^ 5 * E q 5 * E q 8 ^ 4 * E q 20 ^ 2 := by
  have hquad := quad_sum_eq_even_add_odd hq0 hq
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt hq
  have hq20 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hA1 : (∑' A : ℤ, q ^ (2 * (A * A))) = E q 4 ^ 5 / (E q 2 ^ 2 * E q 8 ^ 2) := by
    have ht := (theta_sum hq2).tsum_eq
    have heq : (fun A : ℤ => q ^ (2 * (A * A))) = fun A : ℤ => (q ^ 2) ^ (A * A) := by
      ext A; rw [← zpow_natCast q, ← zpow_mul]; rfl
    rw [heq, ht]
    simp only [E, ← pow_mul, Nat.reduceMul]
  have hA2 : (∑' A : ℤ, q ^ (2 * (A * (A + 1)))) = 2 * E q 8 ^ 2 / E q 4 := by
    have hs := (shifted_sum hq20 hq2).tsum_eq
    have heq : (fun A : ℤ => q ^ (2 * (A * (A + 1)))) = fun A : ℤ => (q ^ 2) ^ (A * A + A) := by
      ext A; rw [← zpow_natCast q, ← zpow_mul]; congr 1; ring
    rw [heq, hs]
    simp only [E, ← pow_mul, Nat.reduceMul]
  have hodd := prod_one_add_zeta5_odd hq
  have heven := prod_one_add_zeta5_even hq0 hq
  have hE2 := E_ne hq 2
  have hE4 := E_ne hq 4
  have hE5 := E_ne hq 5
  have hE8 := E_ne hq 8
  have hE10 := E_ne hq 10
  have hE20 := E_ne hq 20
  have hmain : E q 1 ^ 4 * (∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) =
      E q 1 * E q 4 ^ 6 * E q 10 ^ 2 / (E q 2 ^ 2 * E q 5 * E q 8 ^ 2 * E q 20) -
        2 * q * E q 2 ^ 3 * E q 8 ^ 2 * E q 20 / (E q 4 ^ 2 * E q 10) := by
    have h1 : E q 1 ^ 4 * (∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) =
        (∑' A : ℤ, q ^ (2 * (A * A))) *
          ((∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * B)) * (∑' C : ℤ, zeta5 ^ C * q ^ (C * C))) +
        q * (∑' A : ℤ, q ^ (2 * (A * (A + 1)))) *
          (zeta5 ^ 2 * (∑' B : ℤ, (zeta5 ^ 3) ^ B * q ^ (B * (B + 1))) *
            (∑' C : ℤ, zeta5 ^ C * q ^ (C * (C + 1)))) := by
      dsimp [E]; rw [pow_one]; linear_combination hquad
    rw [h1, hA1, hA2, hodd, heven]
    field_simp
    ring
  linear_combination (norm := (field_simp; ring))
    (E q 2 ^ 2 * E q 4 ^ 2 * E q 5 * E q 8 ^ 2 * E q 10 * E q 20) * hmain

private noncomputable def phi4Series : ℤ⟦X⟧ :=
  PowerSeries.mk fun n => (frobeniusPartitionRepCount 4 n : ℤ)

private lemma represents_phi4Series :
    Represents phi4Series (fun q => ∑' n : ℕ, (frobeniusPartitionRepCount 4 n : ℂ) * q ^ n) := by
  intro τ
  have hlt : ‖Function.Periodic.qParam 1 (τ : ℂ)‖ < 1 :=
    Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hsum : Summable (fun n : ℕ => (frobeniusPartitionRepCount 4 n : ℂ) *
      (Function.Periodic.qParam 1 (τ : ℂ)) ^ n) := by
    apply Summable.of_norm
    have hfw := summable_frobWeightCount hlt
    have h0 := (summable_prod_of_nonneg (fun p : ℤ × ℕ => by positivity)).mp hfw |>.1 0
    refine h0.congr fun n => ?_
    simp [frobWeightCount_zero, norm_pow]
  simpa only [phi4Series, coeff_mk, Int.cast_natCast] using hsum.hasSum

private lemma frob_genfun :
    qEulerProduct 1 ^ 4 * qEulerProduct 2 ^ 2 * qEulerProduct 4 ^ 2 * qEulerProduct 5 *
        qEulerProduct 8 ^ 2 * qEulerProduct 10 * qEulerProduct 20 * phi4Series =
      qEulerProduct 1 * qEulerProduct 4 ^ 8 * qEulerProduct 10 ^ 3 -
        2 * X * qEulerProduct 2 ^ 5 * qEulerProduct 5 * qEulerProduct 8 ^ 4 *
          qEulerProduct 20 ^ 2 := by
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have h2 : Represents 2 (fun _ => 2) := by simpa using represents_const 2
  have lhs := (((((((f 1).pow 4).mul ((f 2).pow 2)).mul ((f 4).pow 2)).mul (f 5)).mul
    ((f 8).pow 2)).mul (f 10)).mul (f 20) |>.mul represents_phi4Series
  have t1 := ((f 1).mul ((f 4).pow 8)).mul ((f 10).pow 3)
  have t2 := (((((h2.mul represents_X).mul ((f 2).pow 5)).mul (f 5)).mul
    ((f 8).pow 4)).mul ((f 20).pow 2))
  exact lhs.eq_of_eval (represents_sub t1 t2) (fun _ => analytic_frob_genfun)

/-! ### Level-5 mixed identity and 2-dissection (Theorem 1) -/

private lemma level_five_mix :
    qEulerProduct 1 ^ 5 * qEulerProduct 10 ^ 2 +
        4 * qEulerProduct 2 ^ 5 * qEulerProduct 5 * qEulerProduct 10 =
      5 * qEulerProduct 1 * qEulerProduct 2 ^ 2 * qEulerProduct 5 ^ 4 := by
  have f (k : ℕ) (hk : k ≠ 0 := by decide) := represents_euler k hk
  have h4 : Represents 4 (fun _ => 4) := by simpa using represents_const 4
  have h5 : Represents 5 (fun _ => 5) := by simpa using represents_const 5
  have lhs := (((f 1).pow 5).mul ((f 10).pow 2)).add
    ((((h4.mul ((f 2).pow 5)).mul (f 5)).mul (f 10)))
  have rhs := (((h5.mul (f 1)).mul ((f 2).pow 2)).mul ((f 5).pow 4))
  refine lhs.eq_of_eval rhs ?_
  intro q hq h
  have hlev := level_five hq h
  have hdual := dual_level_five hq h
  apply mul_right_cancel₀ (E_ne h 5)
  linear_combination 4 * E q 10 * hdual - 5 * E q 1 * hlev

private lemma qEulerProduct_ne_zero (k : ℕ) (hk : k ≠ 0) : qEulerProduct k ≠ 0 := by
  intro h
  have hc := congrArg constantCoeff h
  rw [constantCoeff_qEulerProduct (Nat.pos_of_ne_zero hk), map_zero] at hc
  norm_num at hc

private lemma expand_mul_extract {R : Type*} [CommRing R] (p : ℕ) (hp : p ≠ 0) (r : ℕ)
    (hr : r < p) (A F : R⟦X⟧) (n : ℕ) :
    (expand p hp A * F).coeff (p * n + r) =
      (A * PowerSeries.mk (fun k => F.coeff (p * k + r))).coeff n := by
  rw [coeff_mul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (expand p hp A).coeff i * F.coeff j),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => A.coeff i * (PowerSeries.mk (fun k => F.coeff (p * k + r))).coeff j)]
  simp only [coeff_mk]
  have hsub : (Finset.range (n + 1)).image (p * ·) ⊆ Finset.range (p * n + r + 1) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [Finset.mem_range] at hj ⊢
    nlinarith
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hp h)]
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [coeff_expand_mul]
    congr 1
    have hle : p * j ≤ p * n := Nat.mul_le_mul_left p hjn
    have hexp : p * n + r - p * j = p * (n - j) + r := by
      rw [Nat.add_comm (p * n), Nat.add_sub_assoc hle, ← Nat.mul_sub, Nat.add_comm]
    rw [hexp]
  · intro i hi0 hi
    have hnd : ¬ p ∣ i := by
      intro hd
      obtain ⟨j, rfl⟩ := hd
      apply hi
      refine Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr ?_, rfl⟩
      have hi' : p * j < p * n + r + 1 := Finset.mem_range.mp hi0
      nlinarith
    rw [coeff_expand_of_not_dvd _ _ _ hnd, zero_mul]

private lemma expand_two_mul_even_odd (A B C F : ℤ⟦X⟧)
    (h : expand 2 two_ne_zero A * F = expand 2 two_ne_zero B + X * expand 2 two_ne_zero C) :
    A * PowerSeries.mk (fun n => F.coeff (2 * n)) = B ∧
      A * PowerSeries.mk (fun n => F.coeff (2 * n + 1)) = C := by
  constructor
  · ext n
    have h1 := congrArg (PowerSeries.coeff (2 * n)) h
    have hL := expand_mul_extract 2 two_ne_zero 0 (by decide) A F n
    simp only [add_zero] at hL
    rw [hL, map_add, coeff_expand_mul] at h1
    have hodd : (X * expand 2 two_ne_zero C).coeff (2 * n) = 0 := by
      cases n with
      | zero => simp
      | succ m =>
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, coeff_succ_X_mul,
          coeff_expand_of_not_dvd _ _ _ (by omega)]
    rw [hodd, add_zero] at h1
    exact h1
  · ext n
    have h1 := congrArg (PowerSeries.coeff (2 * n + 1)) h
    have hL := expand_mul_extract 2 two_ne_zero 1 (by decide) A F n
    rw [hL, map_add, coeff_expand_of_not_dvd _ _ _ (by omega), zero_add,
      coeff_succ_X_mul, coeff_expand_mul] at h1
    exact h1

private lemma expand_two_qEulerProduct (k : ℕ) (hk : k ≠ 0) :
    expand 2 two_ne_zero (qEulerProduct k) = qEulerProduct (2 * k) := by
  rw [qEulerProduct_eq_expand k hk, qEulerProduct_eq_expand (2 * k) (mul_ne_zero two_ne_zero hk),
    ← expand_mul]

private lemma frob_two_dissection_aux :
    qEulerProduct 1 ^ 12 * qEulerProduct 4 ^ 4 * qEulerProduct 5 * qEulerProduct 10 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n) : ℤ)) =
      qEulerProduct 1 ^ 3 * qEulerProduct 2 ^ 10 * qEulerProduct 4 ^ 2 * qEulerProduct 5 ^ 2 *
          qEulerProduct 10 +
        2 * X * qEulerProduct 2 ^ 15 * qEulerProduct 5 * qEulerProduct 20 ^ 2 -
        8 * X * qEulerProduct 1 ^ 5 * qEulerProduct 4 ^ 10 * qEulerProduct 10 ^ 3 ∧
    qEulerProduct 1 ^ 6 * qEulerProduct 4 ^ 2 * qEulerProduct 5 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n + 1) : ℤ)) =
      qEulerProduct 2 ^ 7 * qEulerProduct 10 ^ 2 := by
  have hg := frob_genfun
  have hd35 := one_div_f1_cube_f5_two_dissection
  have hd4 := one_div_f1_pow_four_eight_twelve_two_dissection.1
  -- Eliminate f_1 and f_5 from the denominator of phi4Series:
  -- Multiply hg by f_2^24 * f_8^6 * f_10^3 * f_20 and substitute hd35 and hd4!
  let A : ℤ⟦X⟧ := qEulerProduct 1 ^ 26 * qEulerProduct 2 ^ 2 * qEulerProduct 4 ^ 8 *
    qEulerProduct 5 ^ 4 * qEulerProduct 10 ^ 2
  let B : ℤ⟦X⟧ :=
    qEulerProduct 1 ^ 17 * qEulerProduct 2 ^ 12 * qEulerProduct 4 ^ 6 * qEulerProduct 5 ^ 5 *
        qEulerProduct 10 +
      2 * X * qEulerProduct 1 ^ 14 * qEulerProduct 2 ^ 17 * qEulerProduct 4 ^ 4 *
        qEulerProduct 5 ^ 4 * qEulerProduct 20 ^ 2 -
      8 * X * qEulerProduct 1 ^ 19 * qEulerProduct 2 ^ 2 * qEulerProduct 4 ^ 14 *
        qEulerProduct 5 ^ 3 * qEulerProduct 10 ^ 3
  let C : ℤ⟦X⟧ :=
    5 * qEulerProduct 1 ^ 16 * qEulerProduct 2 ^ 11 * qEulerProduct 4 ^ 6 * qEulerProduct 5 ^ 6 *
        qEulerProduct 10 ^ 2 -
      4 * qEulerProduct 1 ^ 15 * qEulerProduct 2 ^ 14 * qEulerProduct 4 ^ 6 * qEulerProduct 5 ^ 3 *
        qEulerProduct 10 ^ 3
  have hcomb : expand 2 two_ne_zero A * phi4Series =
      expand 2 two_ne_zero B + X * expand 2 two_ne_zero C := by
    -- Cancel f_1^4 * f_5 on both sides!
    have hne : qEulerProduct 1 ^ 4 * qEulerProduct 5 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 4 (qEulerProduct_ne_zero 1 one_ne_zero))
        (qEulerProduct_ne_zero 5 (by decide))
    apply mul_left_cancel₀ hne
    dsimp [A, B, C]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, expand_X,
      expand_two_qEulerProduct 1 one_ne_zero, expand_two_qEulerProduct 2 two_ne_zero,
      expand_two_qEulerProduct 4 (by decide), expand_two_qEulerProduct 5 (by decide),
      expand_two_qEulerProduct 10 (by decide), expand_two_qEulerProduct 20 (by decide)]
    norm_num only [Nat.reduceMul]
    linear_combination
      qEulerProduct 2 ^ 24 * qEulerProduct 8 ^ 6 * qEulerProduct 10 ^ 3 * qEulerProduct 20 * hg +
      qEulerProduct 1 * qEulerProduct 2 ^ 14 * qEulerProduct 4 ^ 8 * qEulerProduct 8 ^ 4 *
        qEulerProduct 10 ^ 3 * hd35 -
      2 * X * qEulerProduct 2 ^ 15 * qEulerProduct 5 * qEulerProduct 8 ^ 6 * qEulerProduct 10 ^ 3 *
        qEulerProduct 20 ^ 3 * hd4
  obtain ⟨hE, hO⟩ := expand_two_mul_even_odd A B C phi4Series hcomb
  simp only [phi4Series, coeff_mk] at hE hO
  constructor
  · have hne : qEulerProduct 1 ^ 14 * qEulerProduct 2 ^ 2 * qEulerProduct 4 ^ 4 *
        qEulerProduct 5 ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 14 (qEulerProduct_ne_zero 1 one_ne_zero))
        (pow_ne_zero 2 (qEulerProduct_ne_zero 2 two_ne_zero)))
        (pow_ne_zero 4 (qEulerProduct_ne_zero 4 (by decide))))
        (pow_ne_zero 3 (qEulerProduct_ne_zero 5 (by decide)))
    apply mul_left_cancel₀ hne
    dsimp [A, B] at hE
    linear_combination hE
  · have hne : qEulerProduct 1 ^ 20 * qEulerProduct 2 ^ 2 * qEulerProduct 4 ^ 6 *
        qEulerProduct 5 ^ 2 * qEulerProduct 10 ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
        (pow_ne_zero 20 (qEulerProduct_ne_zero 1 one_ne_zero))
        (pow_ne_zero 2 (qEulerProduct_ne_zero 2 two_ne_zero)))
        (pow_ne_zero 6 (qEulerProduct_ne_zero 4 (by decide))))
        (pow_ne_zero 2 (qEulerProduct_ne_zero 5 (by decide))))
        (pow_ne_zero 2 (qEulerProduct_ne_zero 10 (by decide)))
    apply mul_left_cancel₀ hne
    dsimp [A, C] at hO
    have hmix := level_five_mix
    linear_combination hO -
      qEulerProduct 1 ^ 15 * qEulerProduct 2 ^ 9 * qEulerProduct 4 ^ 6 *
        qEulerProduct 5 ^ 2 * qEulerProduct 10 ^ 2 * hmix

/-! ### Modulo-5 power series machinery and Theorem 5 (`10n + 6`) -/

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private noncomputable abbrev reduceModFive : ℤ⟦X⟧ →+* (ZMod 5)⟦X⟧ :=
  PowerSeries.map (Int.castRingHom (ZMod 5))

private noncomputable def eulerModFive (k : ℕ) : (ZMod 5)⟦X⟧ :=
  reduceModFive (qEulerProduct k)

private lemma eulerModFive_ne (k : ℕ) (hk : k ≠ 0) : eulerModFive k ≠ 0 := by
  intro h
  have hh := congrArg constantCoeff h
  rw [← coeff_zero_eq_constantCoeff, eulerModFive, reduceModFive, coeff_map,
    coeff_zero_eq_constantCoeff, constantCoeff_qEulerProduct (Nat.pos_of_ne_zero hk)] at hh
  simp only [Int.coe_castRingHom, Int.cast_one] at hh
  exact one_ne_zero hh

private lemma reduceModFive_expand (p : ℕ) (hp : p ≠ 0) (F : ℤ⟦X⟧) :
    reduceModFive (expand p hp F) = expand p hp (reduceModFive F) := by
  ext n
  rw [reduceModFive, coeff_map, coeff_expand, coeff_expand]
  split_ifs <;> simp

private lemma expand_five_eq_pow (f : (ZMod 5)⟦X⟧) : expand 5 (by decide) f = f ^ 5 := by
  simpa only [ZMod.card] using FiniteField.PowerSeries.expand_card f

private lemma eulerModFive_five_mul (k : ℕ) (hk : k ≠ 0) :
    eulerModFive (5 * k) = eulerModFive k ^ 5 := by
  rw [← expand_five_eq_pow, eulerModFive, eulerModFive, ← reduceModFive_expand,
    qEulerProduct_eq_expand k hk,
    qEulerProduct_eq_expand (5 * k) (mul_ne_zero (by decide) hk), ← expand_mul]

private lemma eulerModFive_five_mul_expand (k : ℕ) (hk : k ≠ 0) :
    eulerModFive (5 * k) = expand 5 (by decide) (eulerModFive k) := by
  rw [eulerModFive_five_mul k hk, expand_five_eq_pow]

private lemma qEulerProduct_one_eq : qEulerProduct 1 = PowerSeries.pentagonalSeries ℤ := by
  rw [qEulerProduct_eq_expand 1 one_ne_zero, expand_one]; rfl

private lemma coeff_eulerModFive_one_eq_zero_of_mod_five {n : ℕ}
    (hn : n % 5 = 3 ∨ n % 5 = 4) : (eulerModFive 1).coeff n = 0 := by
  rw [eulerModFive, qEulerProduct_one_eq, reduceModFive, coeff_map]
  have hnot : n ∉ Set.range pentagonal := by
    rintro ⟨k, hk⟩
    have h2 := two_mul_natCast_pentagonal k
    rw [hk] at h2
    have hmod : (2 * (n : ℤ)) % 5 = (k * (3 * k - 1)) % 5 := congrArg (· % 5) h2
    have hrem : (k % 5) * (3 * (k % 5) - 1) % 5 = (k * (3 * k - 1)) % 5 := by
      simp [Int.mul_emod, Int.sub_emod]
    have h5 : k % 5 = 0 ∨ k % 5 = 1 ∨ k % 5 = 2 ∨ k % 5 = 3 ∨ k % 5 = 4 := by omega
    rcases h5 with h | h | h | h | h <;> rw [h] at hrem <;> omega
  rw [coeff_pentagonalSeries_eq_zero _ hnot, map_zero]

private lemma coeff_eulerModFive_one_cube_eq_zero_of_mod_five {n : ℕ}
    (hn : n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4) : (eulerModFive 1 ^ 3).coeff n = 0 := by
  have hcube : eulerModFive 1 ^ 3 = reduceModFive jacobiCubeSeries := by
    rw [← pentagonalSeries_pow_three, ← qEulerProduct_one_eq, map_pow]; rfl
  rw [hcube, reduceModFive, coeff_map]
  by_cases htri : ∃ t : ℕ, (t + 1).choose 2 = n
  · obtain ⟨t, ht⟩ := htri
    have hcoeff : jacobiCubeSeries.coeff n = (-1) ^ t * (2 * (t : ℤ) + 1) := by
      rw [← ht, coeff_jacobiCubeSeries_triangle]
    rw [hcoeff]
    have h2 : 2 * n = t * (t + 1) := by
      rw [← ht, Nat.choose_two_right, Nat.add_sub_cancel]
      have hdvd : 2 ∣ (t + 1) * t := by
        rcases Nat.even_or_odd t with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · exact ⟨(m + m + 1) * m, by ring⟩
        · exact ⟨(m + 1) * (2 * m + 1), by ring⟩
      have hmul := Nat.mul_div_cancel' hdvd
      linarith
    have h5 : t % 5 = 2 := by
      have hrem : t % 5 = 0 ∨ t % 5 = 1 ∨ t % 5 = 2 ∨ t % 5 = 3 ∨ t % 5 = 4 := by omega
      rcases hrem with h | h | h | h | h
      · exfalso; have : (t * (t + 1)) % 5 = 0 := by
          rw [Nat.mul_mod, Nat.add_mod, h]
        omega
      · exfalso; have : (t * (t + 1)) % 5 = 2 := by
          rw [Nat.mul_mod, Nat.add_mod, h]
        omega
      · exact h
      · exfalso; have : (t * (t + 1)) % 5 = 2 := by
          rw [Nat.mul_mod, Nat.add_mod, h]
        omega
      · exfalso; have : (t * (t + 1)) % 5 = 0 := by
          rw [Nat.mul_mod, Nat.add_mod, h]
        omega
    have hdvd5 : (5 : ℤ) ∣ (2 * (t : ℤ) + 1) := by omega
    obtain ⟨m, hm⟩ := hdvd5
    simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
    rw [show (2 * (t : ℤ) + 1 : ℤ) = 5 * m by exact hm]
    simp [show (5 : ZMod 5) = 0 by decide]
  · push Not at htri
    rw [coeff_jacobiCubeSeries_eq_zero htri, map_zero]

private lemma coeff_eulerModFive_four_eq_zero_of_mod_five {n : ℕ}
    (hn : n % 5 = 1 ∨ n % 5 = 2) : (eulerModFive 4).coeff n = 0 := by
  have heq : eulerModFive 4 = expand 4 (by decide) (eulerModFive 1) := by
    rw [eulerModFive, eulerModFive, ← reduceModFive_expand,
      qEulerProduct_eq_expand 4 (by decide), qEulerProduct_one_eq]
  rw [heq, coeff_expand]
  split_ifs with hd
  · apply coeff_eulerModFive_one_eq_zero_of_mod_five
    have h4 : 4 * (n / 4) = n := Nat.mul_div_cancel' hd
    omega
  · rfl

private lemma coeff_eulerModFive_four_cube_eq_zero_of_mod_five {n : ℕ}
    (hn : n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3) : (eulerModFive 4 ^ 3).coeff n = 0 := by
  have heq : eulerModFive 4 ^ 3 = expand 4 (by decide) (eulerModFive 1 ^ 3) := by
    rw [map_pow]
    congr 1
    rw [eulerModFive, eulerModFive, ← reduceModFive_expand,
      qEulerProduct_eq_expand 4 (by decide), qEulerProduct_one_eq]
  rw [heq, coeff_expand]
  split_ifs with hd
  · apply coeff_eulerModFive_one_cube_eq_zero_of_mod_five
    have h4 : 4 * (n / 4) = n := Nat.mul_div_cancel' hd
    omega
  · rfl

private lemma frob_ten_mul_add_six_mod_five_aux (n : ℕ) :
    frobeniusPartitionRepCount 4 (10 * n + 6) ≡ 0 [MOD 5] := by
  let evenS : (ZMod 5)⟦X⟧ :=
    reduceModFive (PowerSeries.mk fun k => (frobeniusPartitionRepCount 4 (2 * k) : ℤ))
  have h1 := congrArg reduceModFive frob_two_dissection_aux.1
  simp only [map_add, map_sub, map_mul, map_pow, map_ofNat, PowerSeries.map_X] at h1
  change eulerModFive 1 ^ 12 * eulerModFive 4 ^ 4 * eulerModFive 5 * eulerModFive 10 ^ 2 * evenS =
      eulerModFive 1 ^ 3 * eulerModFive 2 ^ 10 * eulerModFive 4 ^ 2 * eulerModFive 5 ^ 2 *
        eulerModFive 10 +
      2 * X * eulerModFive 2 ^ 15 * eulerModFive 5 * eulerModFive 20 ^ 2 -
      8 * X * eulerModFive 1 ^ 5 * eulerModFive 4 ^ 10 * eulerModFive 10 ^ 3 at h1
  have h5_1 : eulerModFive 5 = eulerModFive 1 ^ 5 := by
    simpa only [mul_one] using eulerModFive_five_mul 1 one_ne_zero
  have h5_2 : eulerModFive 10 = eulerModFive 2 ^ 5 := by
    simpa only [Nat.reduceMul] using eulerModFive_five_mul 2 two_ne_zero
  have h5_4 : eulerModFive 20 = eulerModFive 4 ^ 5 := by
    simpa only [Nat.reduceMul] using eulerModFive_five_mul 4 (by decide)
  have h5zero : (5 : (ZMod 5)⟦X⟧) = 0 := by
    change C (5 : ZMod 5) = 0
    have h5z : (5 : ZMod 5) = 0 := by decide
    rw [h5z, map_zero]
  have hrel : eulerModFive 5 ^ 3 * eulerModFive 20 * evenS =
      eulerModFive 5 ^ 2 * eulerModFive 10 * (eulerModFive 1 * eulerModFive 4 ^ 3) -
        eulerModFive 10 * eulerModFive 20 ^ 2 * (X * eulerModFive 1 ^ 3 * eulerModFive 4) := by
    have hne : eulerModFive 5 * eulerModFive 10 ^ 2 ≠ 0 :=
      mul_ne_zero (eulerModFive_ne 5 (by decide)) (pow_ne_zero 2 (eulerModFive_ne 10 (by decide)))
    apply mul_left_cancel₀ hne
    have h2_10 : eulerModFive 2 ^ 10 = eulerModFive 10 ^ 2 := by rw [h5_2, ← pow_mul]
    have h2_15 : eulerModFive 2 ^ 15 = eulerModFive 10 ^ 3 := by rw [h5_2, ← pow_mul]
    have h4_10 : eulerModFive 4 ^ 10 = eulerModFive 20 ^ 2 := by rw [h5_4, ← pow_mul]
    have h1_12 : eulerModFive 1 ^ 12 = eulerModFive 1 ^ 2 * eulerModFive 5 ^ 2 := by
      rw [h5_1]; ring
    rw [h2_10, h2_15, h4_10, h1_12, ← h5_1] at h1
    have hmul := congrArg (eulerModFive 1 ^ 3 * eulerModFive 4 * ·) h1
    have hL : eulerModFive 1 ^ 3 * eulerModFive 4 *
        (eulerModFive 1 ^ 2 * eulerModFive 5 ^ 2 * eulerModFive 4 ^ 4 * eulerModFive 5 *
          eulerModFive 10 ^ 2 * evenS) =
        eulerModFive 5 * eulerModFive 10 ^ 2 * (eulerModFive 5 ^ 3 * eulerModFive 20 * evenS) := by
      calc _ = (eulerModFive 1 ^ 5) * (eulerModFive 4 ^ 5) * eulerModFive 5 ^ 3 *
            eulerModFive 10 ^ 2 * evenS := by ring
        _ = _ := by rw [← h5_1, ← h5_4]; ring
    have hR1 : eulerModFive 1 ^ 3 * eulerModFive 4 *
        (eulerModFive 1 ^ 3 * eulerModFive 10 ^ 2 * eulerModFive 4 ^ 2 * eulerModFive 5 ^ 2 *
          eulerModFive 10) =
        eulerModFive 5 * eulerModFive 10 ^ 2 *
          (eulerModFive 5 ^ 2 * eulerModFive 10 * (eulerModFive 1 * eulerModFive 4 ^ 3)) := by
      calc _ = (eulerModFive 1 ^ 5) * eulerModFive 1 * eulerModFive 4 ^ 3 *
            eulerModFive 5 ^ 2 * eulerModFive 10 ^ 3 := by ring
        _ = _ := by rw [← h5_1]; ring
    linear_combination hmul - hL + hR1 -
      h5zero * (X * eulerModFive 1 ^ 3 * eulerModFive 4 * eulerModFive 5 * eulerModFive 10 ^ 3 *
        eulerModFive 20 ^ 2)
  have hextract : (eulerModFive 1 ^ 3 * eulerModFive 4) *
      PowerSeries.mk (fun k => evenS.coeff (5 * k + 3)) = 0 := by
    ext k
    have hc := congrArg (PowerSeries.coeff (5 * k + 3)) hrel
    have hL : (eulerModFive 5 ^ 3 * eulerModFive 20 * evenS).coeff (5 * k + 3) =
        ((eulerModFive 1 ^ 3 * eulerModFive 4) *
          PowerSeries.mk (fun j => evenS.coeff (5 * j + 3))).coeff k := by
      have hA : eulerModFive 5 ^ 3 * eulerModFive 20 =
          expand 5 (by decide) (eulerModFive 1 ^ 3 * eulerModFive 4) := by
        rw [map_mul, map_pow, ← eulerModFive_five_mul_expand 1 one_ne_zero,
          ← eulerModFive_five_mul_expand 4 (by decide)]
      rw [hA, expand_mul_extract 5 (by decide) 3 (by decide)]
    have hR1 : (eulerModFive 5 ^ 2 * eulerModFive 10 *
        (eulerModFive 1 * eulerModFive 4 ^ 3)).coeff (5 * k + 3) = 0 := by
      have hB : eulerModFive 5 ^ 2 * eulerModFive 10 =
          expand 5 (by decide) (eulerModFive 1 ^ 2 * eulerModFive 2) := by
        rw [map_mul, map_pow, ← eulerModFive_five_mul_expand 1 one_ne_zero,
          ← eulerModFive_five_mul_expand 2 two_ne_zero]
      rw [hB, expand_mul_extract 5 (by decide) 3 (by decide)]
      have hz : PowerSeries.mk (fun j => (eulerModFive 1 * eulerModFive 4 ^ 3).coeff (5 * j + 3)) =
          0 := by
        ext j
        rw [coeff_mk, map_zero, coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        have hsum : a + b = 5 * j + 3 := Finset.mem_antidiagonal.mp hab
        by_cases ha : a % 5 = 3 ∨ a % 5 = 4
        · rw [coeff_eulerModFive_one_eq_zero_of_mod_five ha, zero_mul]
        · have hb : b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 := by omega
          rw [coeff_eulerModFive_four_cube_eq_zero_of_mod_five hb, mul_zero]
      rw [hz, mul_zero, map_zero]
    have hR2 : (eulerModFive 10 * eulerModFive 20 ^ 2 *
        (X * eulerModFive 1 ^ 3 * eulerModFive 4)).coeff (5 * k + 3) = 0 := by
      have hC : eulerModFive 10 * eulerModFive 20 ^ 2 =
          expand 5 (by decide) (eulerModFive 2 * eulerModFive 4 ^ 2) := by
        rw [map_mul, map_pow, ← eulerModFive_five_mul_expand 2 two_ne_zero,
          ← eulerModFive_five_mul_expand 4 (by decide)]
      rw [hC, expand_mul_extract 5 (by decide) 3 (by decide)]
      have hz : PowerSeries.mk (fun j =>
          (X * eulerModFive 1 ^ 3 * eulerModFive 4).coeff (5 * j + 3)) = 0 := by
        ext j
        rw [coeff_mk, map_zero, mul_assoc, show 5 * j + 3 = (5 * j + 2) + 1 by omega,
          coeff_succ_X_mul, coeff_mul]
        apply Finset.sum_eq_zero
        rintro ⟨a, b⟩ hab
        have hsum : a + b = 5 * j + 2 := Finset.mem_antidiagonal.mp hab
        by_cases ha : a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4
        · rw [coeff_eulerModFive_one_cube_eq_zero_of_mod_five ha, zero_mul]
        · have hb : b % 5 = 1 ∨ b % 5 = 2 := by omega
          rw [coeff_eulerModFive_four_eq_zero_of_mod_five hb, mul_zero]
      rw [hz, mul_zero, map_zero]
    rw [hL, map_sub, hR1, hR2, sub_self] at hc
    simpa only [map_zero] using hc
  have hne : eulerModFive 1 ^ 3 * eulerModFive 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (eulerModFive_ne 1 one_ne_zero)) (eulerModFive_ne 4 (by decide))
  have hzero : PowerSeries.mk (fun k => evenS.coeff (5 * k + 3)) = 0 :=
    (mul_eq_zero.mp hextract).resolve_left hne
  have hn := congrArg (PowerSeries.coeff n) hzero
  simp only [coeff_mk, map_zero, evenS, reduceModFive, coeff_map] at hn
  rw [show 2 * (5 * n + 3) = 10 * n + 6 by omega] at hn
  have hcast : ((frobeniusPartitionRepCount 4 (10 * n + 6) : ℕ) : ZMod 5) = 0 := by
    simpa only [Int.coe_castRingHom, Int.cast_natCast] using hn
  exact Nat.modEq_zero_iff_dvd.mpr ((ZMod.natCast_eq_zero_iff _ _).mp hcast)

/-! ### Gaussian norm-5 bijection for Theorem 6 (`10n + 1`) -/

private lemma coeff_triangularThetaSeries_int (n : ℕ) :
    triangularThetaSeries.coeff n =
      ∑ a ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        if a * (2 * a + 1) = (n : ℤ) then (1 : ℤ) else 0 := by
  have h1 := coeff_triangularThetaSeries n
  have hinj : ∀ a₁ a₂ : ℤ, a₁ * (2 * a₁ + 1) = a₂ * (2 * a₂ + 1) → a₁ = a₂ := by
    intro a₁ a₂ h
    have hsq : (4 * a₁ + 1) ^ 2 = (4 * a₂ + 1) ^ 2 := by linear_combination 8 * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> omega
  have hbound : ∀ a : ℤ, a * (2 * a + 1) = (n : ℤ) →
      a ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
    intro a ha
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  rw [h1]
  split_ifs with hmem
  · rcases Finset.mem_image.mp hmem with ⟨m, _, hm⟩
    have hm2 : (m : ℤ) * ((m : ℤ) + 1) = 2 * (n : ℤ) := by
      have hdvd : 2 ∣ m * (m + 1) := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have hmul : 2 * (m * (m + 1) / 2) = m * (m + 1) := Nat.mul_div_cancel' hdvd
      have hnat : m * (m + 1) = 2 * n := by omega
      exact_mod_cast hnat
    have hex : ∃ a : ℤ, a * (2 * a + 1) = (n : ℤ) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨(k : ℤ), by push_cast at hm2 ⊢; linarith⟩
      · exact ⟨-(k : ℤ) - 1, by push_cast at hm2 ⊢; linarith⟩
    obtain ⟨a₀, ha₀⟩ := hex
    rw [Finset.sum_eq_single a₀]
    · simp [ha₀]
    · intro a _ hne
      rw [ite_eq_right (fun h => hne (hinj a a₀ (h.trans ha₀.symm)))]
    · intro hna; exact (hna (hbound a₀ ha₀)).elim
  · symm
    apply Finset.sum_eq_zero
    intro a _
    rw [ite_eq_right]
    intro ha
    apply hmem
    rw [Finset.mem_image]
    by_cases ha0 : 0 ≤ a
    · refine ⟨2 * a.toNat, Finset.mem_range.mpr (by nlinarith [Int.toNat_of_nonneg ha0]), ?_⟩
      have h2a : ((2 * a.toNat : ℕ) : ℤ) = 2 * a := by omega
      have hmul : (2 * a.toNat) * (2 * a.toNat + 1) = 2 * n := by
        have hz : ((2 * a.toNat : ℕ) : ℤ) * ((2 * a.toNat + 1 : ℕ) : ℤ) = 2 * (n : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one, h2a]; linear_combination 2 * ha
        exact_mod_cast hz
      omega
    · have h2a : ((2 * (-a).toNat - 1 : ℕ) : ℤ) = -2 * a - 1 := by omega
      have hle : ((2 * (-a).toNat - 1 : ℕ) : ℤ) ≤ (n : ℤ) := by
        rw [h2a]; nlinarith
      refine ⟨2 * (-a).toNat - 1, Finset.mem_range.mpr (by omega), ?_⟩
      have hmul : (2 * (-a).toNat - 1) * ((2 * (-a).toNat - 1) + 1) = 2 * n := by
        have hz : ((2 * (-a).toNat - 1 : ℕ) : ℤ) * (((2 * (-a).toNat - 1) + 1 : ℕ) : ℤ) =
            2 * (n : ℤ) := by
          rw [Nat.cast_add, Nat.cast_one, h2a]; linear_combination 2 * ha
        exact_mod_cast hz
      omega

private lemma coeff_jacobiCubeSeries_int (n : ℕ) :
    jacobiCubeSeries.coeff n =
      ∑ b ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        if b * (2 * b + 1) = (n : ℤ) then (4 * b + 1 : ℤ) else 0 := by
  have hinj : ∀ b₁ b₂ : ℤ, b₁ * (2 * b₁ + 1) = b₂ * (2 * b₂ + 1) → b₁ = b₂ := by
    intro b₁ b₂ h
    have hsq : (4 * b₁ + 1) ^ 2 = (4 * b₂ + 1) ^ 2 := by linear_combination 8 * h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h1 | h2 <;> omega
  have hbound : ∀ b : ℤ, b * (2 * b + 1) = (n : ℤ) →
      b ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) := by
    intro b hb
    rw [Finset.mem_Icc]
    constructor <;> nlinarith
  by_cases htri : ∃ t : ℕ, (t + 1).choose 2 = n
  · obtain ⟨t, ht⟩ := htri
    have hcoeff : jacobiCubeSeries.coeff n = (-1) ^ t * (2 * (t : ℤ) + 1) := by
      rw [← ht, coeff_jacobiCubeSeries_triangle]
    rw [hcoeff]
    have ht2 : (t : ℤ) * ((t : ℤ) + 1) = 2 * (n : ℤ) := by
      have hc : (t + 1).choose 2 = t * (t + 1) / 2 := by
        rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      have hdvd : 2 ∣ t * (t + 1) := by
        rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨k * (k + k + 1), by ring⟩
        · exact ⟨(2 * k + 1) * (k + 1), by ring⟩
      have hmul : 2 * (t * (t + 1) / 2) = t * (t + 1) := Nat.mul_div_cancel' hdvd
      have hnat : t * (t + 1) = 2 * n := by omega
      exact_mod_cast hnat
    rcases Nat.even_or_odd t with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hb₀ : (k : ℤ) * (2 * (k : ℤ) + 1) = (n : ℤ) := by push_cast at ht2 ⊢; linarith
      have hsign : (-1 : ℤ) ^ (k + k) = 1 := by
        rw [← two_mul, pow_mul]; norm_num
      rw [hsign, one_mul, Finset.sum_eq_single (k : ℤ)]
      · rw [ite_eq_left hb₀]; push_cast; ring
      · intro b _ hne
        rw [ite_eq_right (fun h => hne (hinj b (k : ℤ) (h.trans hb₀.symm)))]
      · intro hna; exact (hna (hbound (k : ℤ) hb₀)).elim
    · have hb₀ : (-(k : ℤ) - 1) * (2 * (-(k : ℤ) - 1) + 1) = (n : ℤ) := by
        push_cast at ht2 ⊢; linarith
      have hsign : (-1 : ℤ) ^ (2 * k + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hsign, Finset.sum_eq_single (-(k : ℤ) - 1)]
      · rw [ite_eq_left hb₀]; push_cast; ring
      · intro b _ hne
        rw [ite_eq_right (fun h => hne (hinj b (-(k : ℤ) - 1) (h.trans hb₀.symm)))]
      · intro hna; exact (hna (hbound (-(k : ℤ) - 1) hb₀)).elim
  · push Not at htri
    rw [coeff_jacobiCubeSeries_eq_zero htri]
    symm
    apply Finset.sum_eq_zero
    intro b _
    rw [ite_eq_right]
    intro hb
    by_cases hb0 : 0 ≤ b
    · apply htri (2 * b.toNat)
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      have h2b : ((2 * b.toNat : ℕ) : ℤ) = 2 * b := by omega
      have hmul : (2 * b.toNat) * (2 * b.toNat + 1) = 2 * n := by
        have hz : ((2 * b.toNat : ℕ) : ℤ) * ((2 * b.toNat + 1 : ℕ) : ℤ) = 2 * (n : ℤ) := by
          push_cast [h2b]; linarith
        exact_mod_cast hz
      omega
    · apply htri (2 * (-b).toNat - 1)
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
      have h2b : ((2 * (-b).toNat - 1 : ℕ) : ℤ) = -2 * b - 1 := by omega
      have hmul : (2 * (-b).toNat - 1) * ((2 * (-b).toNat - 1) + 1) = 2 * n := by
        have hz : ((2 * (-b).toNat - 1 : ℕ) : ℤ) * (((2 * (-b).toNat - 1) + 1 : ℕ) : ℤ) =
            2 * (n : ℤ) := by
          push_cast [h2b]; linarith
        exact_mod_cast hz
      omega

open sumDistinctPartsModEq_twiceSquare_eq_oddDistinct in
private lemma coeff_signedTwiceSquare_int (n : ℕ) :
    signedTwiceSquare.coeff n =
      ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
        if 2 * k * k = (n : ℤ) then (-1 : ℤ) ^ k.natAbs else 0 := by
  change (sumDistinctPartsModEq_triangular_eq_distinct_half.indexedSeries
    twiceSquare weight).coeff n = _
  simp only [sumDistinctPartsModEq_triangular_eq_distinct_half.indexedSeries, coeff_mk,
    twiceSquare, weight]
  -- indexedSeries sums over m ∈ Finset.range (n + 1): m = 0 gives 1, m ≥ 1 gives 2 * (-1)^m
  have hsum_pos : (∑ k ∈ Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1),
      if 2 * k * k = (n : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
      (if (0 : ℤ) = (n : ℤ) then (1 : ℤ) else 0) +
      ∑ m ∈ Finset.Icc 1 (n + 1),
        if 2 * (m : ℤ) * (m : ℤ) = (n : ℤ) then 2 * (-1 : ℤ) ^ m else 0 := by
    -- Split Icc (-n-1) (n+1) into {0}, positive [1..n+1], negative [-(n+1)..-1]
    have hneg : ∑ k ∈ Finset.Icc (-(n : ℤ) - 1) (-1),
        (if 2 * k * k = (n : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ m ∈ Finset.Icc 1 (n + 1),
          if 2 * (m : ℤ) * (m : ℤ) = (n : ℤ) then (-1 : ℤ) ^ m else 0 := by
      refine Finset.sum_bij (fun k _ => k.natAbs) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; refine ⟨-(m : ℤ), ?_, by simp⟩
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk' : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos (by omega)
        rw [hk']; simp [mul_neg, neg_mul]
    have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) ((n : ℤ) + 1),
        (if 2 * k * k = (n : ℤ) then (-1 : ℤ) ^ k.natAbs else 0) =
        ∑ m ∈ Finset.Icc 1 (n + 1),
          if 2 * (m : ℤ) * (m : ℤ) = (n : ℤ) then (-1 : ℤ) ^ m else 0 := by
      refine Finset.sum_bij (fun k _ => k.toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
      · intro m hm; refine ⟨(m : ℤ), ?_, by simp⟩
        simp only [Finset.mem_Icc] at hm ⊢; omega
      · intro k hk
        simp only [Finset.mem_Icc] at hk
        have hk1 : (k.toNat : ℤ) = k := Int.toNat_of_nonneg (by omega)
        have hk2 : k.natAbs = k.toNat := by omega
        rw [hk1, hk2]
    have hpart : Finset.Icc (-(n : ℤ) - 1) ((n : ℤ) + 1) =
        Finset.Icc (-(n : ℤ) - 1) (-1) ∪ ({0} ∪ Finset.Icc (1 : ℤ) ((n : ℤ) + 1)) := by
      ext k; simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton]; omega
    rw [hpart, Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2; omega),
      Finset.sum_union (by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Icc, Finset.mem_singleton] at hk1 hk2; omega),
      Finset.sum_singleton, hneg, hpos]
    simp only [mul_zero, Int.natAbs_zero, pow_zero]
    rw [← add_assoc, add_comm (∑ m ∈ Finset.Icc 1 (n + 1), _), add_assoc, ← Finset.sum_add_distrib]
    congr 1
    apply Finset.sum_congr rfl; intro m _; split_ifs <;> ring
  rw [hsum_pos]
  rw [Finset.sum_range_succ']
  simp only [pow_two, mul_zero, Nat.succ_ne_zero, ↓reduceIte]
  rw [add_comm]
  congr 1
  · split_ifs <;> omega
  · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    have htop : 2 * ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) : ℤ) ≠ (n : ℤ) := by
      push_cast; nlinarith
    rw [ite_eq_right htop, add_zero]
    refine Finset.sum_bij (fun m _ => m + 1) ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_range, Finset.mem_Icc] at hm ⊢; omega
    · intro m₁ _ m₂ _ h; omega
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m _
      have hiff : 2 * ((m + 1) * (m + 1)) = n ↔
          2 * ((m + 1 : ℕ) : ℤ) * ((m + 1 : ℕ) : ℤ) = (n : ℤ) := by
        constructor <;> intro h
        · exact_mod_cast (by linarith : 2 * (m + 1) * (m + 1) = n)
        · zify; push_cast at h ⊢; linarith
      by_cases h1 : 2 * ((m + 1) * (m + 1)) = n
      · rw [ite_eq_left h1, ite_eq_left (hiff.mp h1)]
      · rw [ite_eq_right h1, ite_eq_right (mt hiff.mpr h1)]

open sumDistinctPartsModEq_twiceSquare_eq_oddDistinct in
private lemma coeff_psi_mul_f4_cube_box (n : ℕ) :
    ((reduceModFive triangularThetaSeries) * eulerModFive 4 ^ 3).coeff (5 * n) =
      ∑ a ∈ Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2),
        ∑ b ∈ Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2),
          if a * (2 * a + 1) + 4 * (b * (2 * b + 1)) = 5 * (n : ℤ) then ((4 * b + 1 : ℤ) : ZMod 5)
          else 0 := by
  let M : ℤ := 5 * (n : ℤ) + 2
  have h4c : eulerModFive 4 ^ 3 = expand 4 (by decide) (reduceModFive jacobiCubeSeries) := by
    rw [eulerModFive, ← map_pow, ← reduceModFive_expand,
      qEulerProduct_eq_expand 4 (by decide), ← map_pow, pentagonalSeries_pow_three]
  rw [h4c, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (reduceModFive triangularThetaSeries).coeff i *
        (expand 4 (by decide) (reduceModFive jacobiCubeSeries)).coeff j)]
  have hstep : ∀ i ∈ Finset.range (5 * n + 1),
      (reduceModFive triangularThetaSeries).coeff i *
        (expand 4 (by decide) (reduceModFive jacobiCubeSeries)).coeff (5 * n - i) =
      ∑ a ∈ Finset.Icc (-M) M, ∑ b ∈ Finset.Icc (-M) M,
        if a * (2 * a + 1) = (i : ℤ) ∧ 4 * (b * (2 * b + 1)) = ((5 * n - i : ℕ) : ℤ)
        then ((4 * b + 1 : ℤ) : ZMod 5) else 0 := by
    intro i hi
    have hiN : i ≤ 5 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [reduceModFive, coeff_map, coeff_triangularThetaSeries_int, map_sum]
    have hsub_a : Finset.Icc (-(i : ℤ) - 1) ((i : ℤ) + 1) ⊆ Finset.Icc (-M) M := by
      intro a ha; simp only [Finset.mem_Icc] at ha ⊢; dsimp [M]; omega
    rw [Finset.sum_subset hsub_a (fun a _ ha => by
      have hnot : a * (2 * a + 1) ≠ (i : ℤ) := by
        intro h; apply ha; rw [Finset.mem_Icc]; constructor <;> nlinarith
      simp [hnot])]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro a _
    by_cases ha : a * (2 * a + 1) = (i : ℤ)
    · simp only [ha, ↓reduceIte, map_one, one_mul, true_and]
      rw [coeff_expand]
      split_ifs with hd
      · rw [coeff_map, coeff_jacobiCubeSeries_int, map_sum]
        have hsub_b : Finset.Icc (-(((5 * n - i) / 4 : ℕ) : ℤ) - 1)
            ((((5 * n - i) / 4 : ℕ) : ℤ) + 1) ⊆ Finset.Icc (-M) M := by
          intro b hb; simp only [Finset.mem_Icc] at hb ⊢; dsimp [M]; omega
        rw [Finset.sum_subset hsub_b (fun b _ hb => by
          have hnot : b * (2 * b + 1) ≠ (((5 * n - i) / 4 : ℕ) : ℤ) := by
            intro h; apply hb; rw [Finset.mem_Icc]; constructor <;> nlinarith
          rw [ite_eq_right hnot, map_zero])]
        apply Finset.sum_congr rfl; intro b _
        have h4 : 4 * (((5 * n - i) / 4 : ℕ) : ℤ) = ((5 * n - i : ℕ) : ℤ) := by
          exact_mod_cast Nat.mul_div_cancel' hd
        by_cases hb : b * (2 * b + 1) = (((5 * n - i) / 4 : ℕ) : ℤ)
        · have hb' : 4 * (b * (2 * b + 1)) = ((5 * n - i : ℕ) : ℤ) := by linarith
          rw [ite_eq_left hb, ite_eq_left hb']; rfl
        · have hb' : 4 * (b * (2 * b + 1)) ≠ ((5 * n - i : ℕ) : ℤ) := by omega
          rw [ite_eq_right hb, ite_eq_right hb', map_zero]
      · symm
        apply Finset.sum_eq_zero; intro b _
        rw [ite_eq_right]; intro hb
        apply hd
        have hnn : 0 ≤ b * (2 * b + 1) := by
          rcases le_or_gt 0 b with h | h <;> nlinarith
        exact ⟨(b * (2 * b + 1)).toNat, by omega⟩
    · simp [ha]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro b _
  by_cases hsum : a * (2 * a + 1) + 4 * (b * (2 * b + 1)) = 5 * (n : ℤ)
  · have ha_nn : 0 ≤ a * (2 * a + 1) := by rcases le_or_gt 0 a with h | h <;> nlinarith
    have hb_nn : 0 ≤ b * (2 * b + 1) := by rcases le_or_gt 0 b with h | h <;> nlinarith
    let i₀ : ℕ := (a * (2 * a + 1)).toNat
    have hi₀_eq : (i₀ : ℤ) = a * (2 * a + 1) := Int.toNat_of_nonneg ha_nn
    have hi₀_mem : i₀ ∈ Finset.range (5 * n + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left hsum, Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hi₀_eq.symm, by omega⟩]
    · intro i _ hne
      rw [ite_eq_right (fun h => hne (by omega))]
    · intro hni; exact (hni hi₀_mem).elim
  · rw [ite_eq_right hsum]
    apply Finset.sum_eq_zero; intro i hi
    have hiN : i ≤ 5 * n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [ite_eq_right (fun h => hsum (by omega))]

open sumDistinctPartsModEq_twiceSquare_eq_oddDistinct in
private lemma coeff_f1_cube_mul_twiceSq_box (n : ℕ) :
    (eulerModFive 1 ^ 3 * reduceModFive signedTwiceSquare).coeff n =
      ∑ c ∈ Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2),
        ∑ k ∈ Finset.Icc (-(5 * (n : ℤ) + 2)) (5 * (n : ℤ) + 2),
          if c * (2 * c + 1) + 2 * k * k = (n : ℤ) then
            (((-1 : ℤ) ^ k.natAbs * (4 * c + 1) : ℤ) : ZMod 5)
          else 0 := by
  let M : ℤ := 5 * (n : ℤ) + 2
  have h1c : eulerModFive 1 ^ 3 = reduceModFive jacobiCubeSeries := by
    rw [eulerModFive, ← map_pow, qEulerProduct_one_eq, pentagonalSeries_pow_three]
  rw [h1c, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
      (reduceModFive jacobiCubeSeries).coeff i * (reduceModFive signedTwiceSquare).coeff j)]
  have hstep : ∀ i ∈ Finset.range (n + 1),
      (reduceModFive jacobiCubeSeries).coeff i *
        (reduceModFive signedTwiceSquare).coeff (n - i) =
      ∑ c ∈ Finset.Icc (-M) M, ∑ k ∈ Finset.Icc (-M) M,
        if c * (2 * c + 1) = (i : ℤ) ∧ 2 * k * k = ((n - i : ℕ) : ℤ)
        then (((-1 : ℤ) ^ k.natAbs * (4 * c + 1) : ℤ) : ZMod 5) else 0 := by
    intro i hi
    have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [reduceModFive, coeff_map, coeff_map, coeff_jacobiCubeSeries_int,
      coeff_signedTwiceSquare_int, map_sum, map_sum]
    have hsub_c : Finset.Icc (-(i : ℤ) - 1) ((i : ℤ) + 1) ⊆ Finset.Icc (-M) M := by
      intro c hc; simp only [Finset.mem_Icc] at hc ⊢; dsimp [M]; omega
    have hsub_k : Finset.Icc (-((n - i : ℕ) : ℤ) - 1) (((n - i : ℕ) : ℤ) + 1) ⊆
        Finset.Icc (-M) M := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; dsimp [M]; omega
    rw [Finset.sum_subset hsub_c (fun c _ hc => by
      have hnot : c * (2 * c + 1) ≠ (i : ℤ) := by
        intro h; apply hc; rw [Finset.mem_Icc]; constructor <;> nlinarith
      simp [hnot]),
      Finset.sum_subset hsub_k (fun k _ hk => by
      have hnot : 2 * k * k ≠ ((n - i : ℕ) : ℤ) := by
        intro h; apply hk; rw [Finset.mem_Icc]; constructor <;> nlinarith
      simp [hnot])]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro c _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    by_cases hc : c * (2 * c + 1) = (i : ℤ) <;> by_cases hk : 2 * k * k = ((n - i : ℕ) : ℤ)
    · rw [ite_eq_left hc, ite_eq_left hk, ite_eq_left ⟨hc, hk⟩]
      simp only [eq_intCast]; push_cast; ring
    · rw [ite_eq_left hc, ite_eq_right hk, ite_eq_right (fun h => hk h.2), map_zero, mul_zero]
    · rw [ite_eq_right hc, map_zero, zero_mul, ite_eq_right (fun h => hc h.1)]
    · rw [ite_eq_right hc, map_zero, zero_mul, ite_eq_right (fun h => hc h.1)]
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  by_cases hsum : c * (2 * c + 1) + 2 * k * k = (n : ℤ)
  · have hc_nn : 0 ≤ c * (2 * c + 1) := by rcases le_or_gt 0 c with h | h <;> nlinarith
    have hk_nn : 0 ≤ 2 * k * k := by
      have : 0 ≤ k * k := mul_self_nonneg k
      linarith
    let i₀ : ℕ := (c * (2 * c + 1)).toNat
    have hi₀_eq : (i₀ : ℤ) = c * (2 * c + 1) := Int.toNat_of_nonneg hc_nn
    have hi₀_mem : i₀ ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    rw [ite_eq_left hsum, Finset.sum_eq_single i₀]
    · rw [ite_eq_left ⟨hi₀_eq.symm, by omega⟩]
    · intro i _ hne
      rw [ite_eq_right (fun h => hne (by omega))]
    · intro hni; exact (hni hi₀_mem).elim
  · rw [ite_eq_right hsum]
    apply Finset.sum_eq_zero; intro i hi
    have hiN : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [ite_eq_right (fun h => hsum (by omega))]

private lemma gaussian_norm_five_case1 (n : ℕ) :
    let M : ℤ := 5 * (n : ℤ) + 2
    let B := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
    (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) =
        5 * (n : ℤ) ∧ (5 : ℤ) ∣ (p.1 - p.2)), ((4 * p.2 + 1 : ℤ) : ZMod 5)) =
      ∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ (2 : ℤ) ∣ p.2),
        ((4 * p.1 + 1 - 2 * p.2 : ℤ) : ZMod 5) := by
  intro M B
  refine Finset.sum_bij (fun p _ => ((p.1 + 4 * p.2) / 5, 2 * ((p.1 - p.2) / 5)))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨_, hwt, ⟨d, hd⟩⟩ := hp
    have hdiv1 : (a - b) / 5 = d := by omega
    have hdiv2 : (a + 4 * b) / 5 = b + d := by omega
    rw [hdiv1, hdiv2]
    have hwt' : (b + d) * (2 * (b + d) + 1) + 2 * (2 * d) * (2 * d) = (n : ℤ) := by
      have h1 : a = b + 5 * d := by omega
      subst h1; linarith
    refine ⟨⟨⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩,
             ⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩⟩, hwt', ⟨d, by ring⟩⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    obtain ⟨_, _, ⟨d₁, hd₁⟩⟩ := hp₁
    obtain ⟨_, _, ⟨d₂, hd₂⟩⟩ := hp₂
    simp only [Prod.mk.injEq] at heq
    ext <;> dsimp <;> omega
  · rintro ⟨c, k⟩ hp
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨_, hwt, ⟨d, rfl⟩⟩ := hp
    refine ⟨(c + 4 * d, c - d), ?_, ?_⟩
    · simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hwt' : (c + 4 * d) * (2 * (c + 4 * d) + 1) + 4 * ((c - d) * (2 * (c - d) + 1)) =
          5 * (n : ℤ) := by linarith
      have ha_nn : 0 ≤ (c + 4 * d) * (2 * (c + 4 * d) + 1) := by
        rcases le_or_gt 0 (c + 4 * d) with h | h <;> nlinarith
      have hb_nn : 0 ≤ (c - d) * (2 * (c - d) + 1) := by
        rcases le_or_gt 0 (c - d) with h | h <;> nlinarith
      refine ⟨⟨⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩,
               ⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩⟩, hwt', ⟨d, by ring⟩⟩
    · simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨_, _, ⟨d, hd⟩⟩ := hp
    congr 1; omega

private lemma gaussian_norm_five_case2 (n : ℕ) :
    let M : ℤ := 5 * (n : ℤ) + 2
    let B := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
    (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) =
        5 * (n : ℤ) ∧ (5 : ℤ) ∣ (p.1 + p.2 - 2)), ((4 * p.2 + 1 : ℤ) : ZMod 5)) =
      ∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ ¬ (2 : ℤ) ∣ p.2),
        ((2 * p.2 - (4 * p.1 + 1) : ℤ) : ZMod 5) := by
  intro M B
  refine Finset.sum_bij (fun p _ => ((p.1 + p.2 - 2) / 5 - p.2, 2 * ((p.1 + p.2 - 2) / 5) + 1))
    ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ hp
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
    obtain ⟨_, hwt, ⟨t, ht⟩⟩ := hp
    have hdiv : (a + b - 2) / 5 = t := by omega
    rw [hdiv]
    have hwt' : (t - b) * (2 * (t - b) + 1) + 2 * (2 * t + 1) * (2 * t + 1) = (n : ℤ) := by
      have h1 : a = 5 * t + 2 - b := by omega
      subst h1; linarith
    refine ⟨⟨⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩,
             ⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩⟩, hwt', by omega⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ heq
    simp only [Finset.mem_filter] at hp₁ hp₂
    obtain ⟨_, _, ⟨t₁, ht₁⟩⟩ := hp₁
    obtain ⟨_, _, ⟨t₂, ht₂⟩⟩ := hp₂
    simp only [Prod.mk.injEq] at heq
    ext <;> dsimp <;> omega
  · rintro ⟨c, k⟩ hp
    simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
    obtain ⟨_, hwt, hodd⟩ := hp
    let t : ℤ := (k - 1) / 2
    have hk : k = 2 * t + 1 := by dsimp [t]; omega
    refine ⟨(c + 4 * t + 2, t - c), ?_, ?_⟩
    · simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      have hwt' : (c + 4 * t + 2) * (2 * (c + 4 * t + 2) + 1) +
          4 * ((t - c) * (2 * (t - c) + 1)) = 5 * (n : ℤ) := by
        rw [hk] at hwt; linarith
      have ha_nn : 0 ≤ (c + 4 * t + 2) * (2 * (c + 4 * t + 2) + 1) := by
        rcases le_or_gt 0 (c + 4 * t + 2) with h | h <;> nlinarith
      have hb_nn : 0 ≤ (t - c) * (2 * (t - c) + 1) := by
        rcases le_or_gt 0 (t - c) with h | h <;> nlinarith
      refine ⟨⟨⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩,
               ⟨by dsimp [M]; nlinarith, by dsimp [M]; nlinarith⟩⟩, hwt', ⟨t, by ring⟩⟩
    · simp only [Prod.mk.injEq]; exact ⟨by omega, by omega⟩
  · rintro ⟨a, b⟩ hp
    simp only [Finset.mem_filter] at hp
    obtain ⟨_, _, ⟨t, ht⟩⟩ := hp
    congr 1; omega

open sumDistinctPartsModEq_twiceSquare_eq_oddDistinct in
private lemma gaussian_norm_five_coeff (n : ℕ) :
    ((reduceModFive triangularThetaSeries) * eulerModFive 4 ^ 3).coeff (5 * n) =
      (eulerModFive 1 ^ 3 * reduceModFive signedTwiceSquare).coeff n := by
  let M : ℤ := 5 * (n : ℤ) + 2
  rw [coeff_psi_mul_f4_cube_box n, coeff_f1_cube_mul_twiceSq_box n]
  let B := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  have hL_split : (∑ a ∈ Finset.Icc (-M) M, ∑ b ∈ Finset.Icc (-M) M,
      if a * (2 * a + 1) + 4 * (b * (2 * b + 1)) = 5 * (n : ℤ) then ((4 * b + 1 : ℤ) : ZMod 5)
      else 0) =
      (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) = 5 * (n : ℤ) ∧
          (5 : ℤ) ∣ (p.1 - p.2)), ((4 * p.2 + 1 : ℤ) : ZMod 5)) +
      (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) = 5 * (n : ℤ) ∧
          (5 : ℤ) ∣ (p.1 + p.2 - 2)), ((4 * p.2 + 1 : ℤ) : ZMod 5)) := by
    rw [← Finset.sum_product']
    have hsplit_fn : ∀ p ∈ B,
        (if p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) = 5 * (n : ℤ) then
          ((4 * p.2 + 1 : ℤ) : ZMod 5) else 0) =
        (if p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) = 5 * (n : ℤ) ∧
            (5 : ℤ) ∣ (p.1 - p.2) then ((4 * p.2 + 1 : ℤ) : ZMod 5) else 0) +
        (if p.1 * (2 * p.1 + 1) + 4 * (p.2 * (2 * p.2 + 1)) = 5 * (n : ℤ) ∧
            (5 : ℤ) ∣ (p.1 + p.2 - 2) then ((4 * p.2 + 1 : ℤ) : ZMod 5) else 0) := by
      rintro ⟨a, b⟩ _
      by_cases hwt : a * (2 * a + 1) + 4 * (b * (2 * b + 1)) = 5 * (n : ℤ)
      · have hsq : (5 : ℤ) ∣ ((4 * a + 1) ^ 2 - (4 * b + 1) ^ 2) := by
          refine ⟨8 * (n : ℤ) + 1 - (4 * b + 1) ^ 2, ?_⟩
          have h1 : (4 * a + 1) ^ 2 + 4 * (4 * b + 1) ^ 2 = 40 * (n : ℤ) + 5 := by
            linear_combination 8 * hwt
          linarith
        have hdvd_or : (5 : ℤ) ∣ (a - b) ∨ (5 : ℤ) ∣ (a + b - 2) := by
          have h1 : ((4 * a + 1) ^ 2 - (4 * b + 1) ^ 2) % 5 = 0 := Int.emod_eq_zero_of_dvd hsq
          have ha5 : a % 5 = 0 ∨ a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
          have hb5 : b % 5 = 0 ∨ b % 5 = 1 ∨ b % 5 = 2 ∨ b % 5 = 3 ∨ b % 5 = 4 := by omega
          have hmod : ((4 * (a % 5) + 1) ^ 2 - (4 * (b % 5) + 1) ^ 2) % 5 = 0 := by
            rw [← h1]
            simp only [Int.sub_emod, pow_two, Int.mul_emod, Int.add_emod, Int.emod_emod]
          rcases ha5 with ha | ha | ha | ha | ha <;> rcases hb5 with hb | hb | hb | hb | hb <;>
            rw [ha, hb] at hmod <;> omega
        by_cases h1 : (5 : ℤ) ∣ (a - b) <;> by_cases h2 : (5 : ℤ) ∣ (a + b - 2)
        · have hb0 : (5 : ℤ) ∣ (4 * b + 1) := by omega
          obtain ⟨t, ht⟩ := hb0
          have hz : ((4 * b + 1 : ℤ) : ZMod 5) = 0 := by
            rw [ht]; simp [show (5 : ZMod 5) = 0 by decide]
          simp [hwt, h1, h2, hz]
        · simp [hwt, h1, h2]
        · simp [hwt, h1, h2]
        · exact (hdvd_or.elim h1 h2).elim
      · simp [hwt]
    rw [Finset.sum_congr rfl hsplit_fn, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← Finset.sum_filter]
  have hCase1 := gaussian_norm_five_case1 n
  have hCase2 := gaussian_norm_five_case2 n
  have hzero_linear : ∀ (P : ℤ × ℤ → Prop) [DecidablePred P],
      (∀ p, P p ↔ P (p.1, -p.2)) →
      (∑ p ∈ B.filter P, ((2 * p.2 : ℤ) : ZMod 5)) = 0 := by
    intro P _ hP
    have hneg : (∑ p ∈ B.filter P, ((2 * p.2 : ℤ) : ZMod 5)) =
        -(∑ p ∈ B.filter P, ((2 * p.2 : ℤ) : ZMod 5)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => (p.1, -p.2)) ?_ ?_ ?_ ?_
      · rintro ⟨c, k⟩ hp
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, by omega, by omega⟩, (hP (c, k)).mp hp.2⟩
      · rintro ⟨c₁, k₁⟩ _ ⟨c₂, k₂⟩ _ heq
        simp only [Prod.mk.injEq] at heq
        exact Prod.ext heq.1 (by omega)
      · rintro ⟨c, k⟩ hp
        refine ⟨(c, -k), ?_, by simp⟩
        simp only [B, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp ⊢
        exact ⟨⟨hp.1.1, by omega, by omega⟩, (hP (c, -k)).mpr (by simpa using hp.2)⟩
      · rintro ⟨c, k⟩ _; push_cast; ring
    have h2 : (2 : ZMod 5) * (∑ p ∈ B.filter P, ((2 * p.2 : ℤ) : ZMod 5)) = 0 := by
      rw [two_mul]
      conv_rhs => rw [← add_neg_cancel (∑ p ∈ B.filter P, ((2 * p.2 : ℤ) : ZMod 5))]
      rw [← hneg]
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  have hz1 := hzero_linear
    (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ (2 : ℤ) ∣ p.2)
    (fun ⟨c, k⟩ => by
      simp only [mul_neg, neg_mul, neg_neg, dvd_neg])
  have hz2 := hzero_linear
    (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ ¬ (2 : ℤ) ∣ p.2)
    (fun ⟨c, k⟩ => by
      simp only [mul_neg, neg_mul, neg_neg, dvd_neg])
  have h1_simp : (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧
        (2 : ℤ) ∣ p.2), ((4 * p.1 + 1 - 2 * p.2 : ℤ) : ZMod 5)) =
      ∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ (2 : ℤ) ∣ p.2),
        (((-1 : ℤ) ^ p.2.natAbs * (4 * p.1 + 1) : ℤ) : ZMod 5) := by
    have hsub : (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧
          (2 : ℤ) ∣ p.2), ((4 * p.1 + 1 - 2 * p.2 : ℤ) : ZMod 5)) =
        (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ (2 : ℤ) ∣ p.2),
          ((4 * p.1 + 1 : ℤ) : ZMod 5)) -
        (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ (2 : ℤ) ∣ p.2),
          ((2 * p.2 : ℤ) : ZMod 5)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; push_cast; ring
    rw [hsub, hz1, sub_zero]
    apply Finset.sum_congr rfl; rintro ⟨c, k⟩ hp
    have hd : (2 : ℤ) ∣ k := (Finset.mem_filter.mp hp).2.2
    have hev : Even k.natAbs := by
      obtain ⟨m, hm⟩ := hd
      exact ⟨m.natAbs, by omega⟩
    rw [hev.neg_one_pow, one_mul]
  have h2_simp : (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧
        ¬ (2 : ℤ) ∣ p.2), ((2 * p.2 - (4 * p.1 + 1) : ℤ) : ZMod 5)) =
      ∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ ¬ (2 : ℤ) ∣ p.2),
        (((-1 : ℤ) ^ p.2.natAbs * (4 * p.1 + 1) : ℤ) : ZMod 5) := by
    have hsub : (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧
          ¬ (2 : ℤ) ∣ p.2), ((2 * p.2 - (4 * p.1 + 1) : ℤ) : ZMod 5)) =
        (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ ¬ (2 : ℤ) ∣ p.2),
          ((2 * p.2 : ℤ) : ZMod 5)) -
        (∑ p ∈ B.filter (fun p => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ) ∧ ¬ (2 : ℤ) ∣ p.2),
          ((4 * p.1 + 1 : ℤ) : ZMod 5)) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro p _; push_cast; ring
    rw [hsub, hz2, zero_sub, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; rintro ⟨c, k⟩ hp
    have hnd : ¬ (2 : ℤ) ∣ k := (Finset.mem_filter.mp hp).2.2
    have hodd : Odd k.natAbs := by
      rcases Nat.even_or_odd k.natAbs with hev | hodd
      · exfalso; apply hnd
        obtain ⟨m, hm⟩ := hev
        exact Int.natCast_dvd.mpr ⟨m, by omega⟩
      · exact hodd
    rw [hodd.neg_one_pow]; push_cast; ring
  rw [hL_split, hCase1, hCase2, h1_simp, h2_simp]
  rw [← Finset.sum_product']
  rw [← Finset.sum_filter (p := fun p : ℤ × ℤ => p.1 * (2 * p.1 + 1) + 2 * p.2 * p.2 = (n : ℤ))]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (p := fun p : ℤ × ℤ => (2 : ℤ) ∣ p.2)]
  congr 1 <;> rw [Finset.filter_filter]

/-! ### Quintuple product specialization `f₁⁵ = f₂² ∑_{k∈ℤ} (6k+1) q^{k(3k+1)/2}` -/

private lemma pent_int_inj {k₁ k₂ : ℤ} (h : k₁ * (3 * k₁ + 1) = k₂ * (3 * k₂ + 1)) :
    k₁ = k₂ := by
  have hfac : (k₁ - k₂) * (3 * (k₁ + k₂) + 1) = 0 := by linarith
  rcases mul_eq_zero.mp hfac with h1 | h2 <;> omega

private lemma pent_int_nonneg (k : ℤ) : 0 ≤ k * (3 * k + 1) := by
  rcases le_or_gt 0 k with h | h <;> nlinarith

private lemma pent_int_even (k : ℤ) : (2 : ℤ) ∣ k * (3 * k + 1) := by
  rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (3 * (m + m) + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (3 * m + 2), by ring⟩

private def pentIdx (k : ℤ) : ℕ := (k * (3 * k + 1) / 2).toNat

private lemma two_mul_pentIdx (k : ℤ) : 2 * (pentIdx k : ℤ) = k * (3 * k + 1) := by
  have hnn : 0 ≤ k * (3 * k + 1) / 2 := Int.ediv_nonneg (pent_int_nonneg k) (by decide)
  have h1 : (pentIdx k : ℤ) = k * (3 * k + 1) / 2 := Int.toNat_of_nonneg hnn
  rw [h1]
  exact Int.mul_ediv_cancel' (pent_int_even k)

private lemma pentIdx_inj : Function.Injective pentIdx := by
  intro k₁ k₂ h
  apply pent_int_inj
  have h1 := two_mul_pentIdx k₁
  have h2 := two_mul_pentIdx k₂
  omega

open scoped Classical in
private noncomputable def quintupleSeries : ℤ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if h : ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) then 6 * h.choose + 1 else 0

private lemma coeff_quintupleSeries_of_eq {n : ℕ} {k : ℤ}
    (h : k * (3 * k + 1) = 2 * (n : ℤ)) :
    quintupleSeries.coeff n = 6 * k + 1 := by
  have hex : ∃ k' : ℤ, k' * (3 * k' + 1) = 2 * (n : ℤ) := ⟨k, h⟩
  simp only [quintupleSeries, coeff_mk, dite_eq_left hex]
  have heq : hex.choose = k := pent_int_inj (hex.choose_spec.trans h.symm)
  rw [heq]

private lemma coeff_quintupleSeries_of_not {n : ℕ}
    (h : ¬ ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ)) :
    quintupleSeries.coeff n = 0 := by
  simp only [quintupleSeries, coeff_mk, dite_eq_right h]

private lemma summable_linear_pent {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (fun k : ℤ => (|(6 * k + 1 : ℤ)| : ℝ) * ‖q‖ ^ pentIdx k) := by
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  rw [summable_int_iff_summable_nat_and_neg]
  have hpos : ∀ c : ℕ, Summable (fun m : ℕ => (c * m + 1 : ℝ) * ‖q‖ ^ m) := by
    intro c
    have hg : Summable (fun m : ℕ => ‖q‖ ^ m) := summable_geometric_of_lt_one hqnn hq
    have hmg : Summable (fun m : ℕ => (m : ℝ) * ‖q‖ ^ m) := by
      have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
        (show ‖(‖q‖ : ℝ)‖ < 1 by simpa [Real.norm_of_nonneg hqnn] using hq)
      simpa [pow_one] using h1
    exact ((hmg.mul_left (c : ℝ)).add hg).congr (fun m => by ring)
  constructor
  · apply Summable.of_nonneg_of_le (fun m => by positivity) _ (hpos 6)
    intro m
    have h1 : (|(6 * (m : ℤ) + 1 : ℤ)| : ℝ) = (6 : ℝ) * m + 1 := by
      have : (0 : ℤ) ≤ 6 * (m : ℤ) + 1 := by omega
      rw [← Int.cast_abs, abs_of_nonneg this]; push_cast; ring
    rw [h1]
    have hle : m ≤ pentIdx (m : ℤ) := by
      have h2 := two_mul_pentIdx (m : ℤ)
      nlinarith
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hqnn hq.le hle) (by positivity)
  · apply Summable.of_nonneg_of_le (fun m => by positivity) _ (hpos 6)
    intro m
    have h1 : (|(6 * (-(m : ℤ)) + 1 : ℤ)| : ℝ) ≤ (6 : ℝ) * m + 1 := by
      rcases m with _ | m
      · norm_num
      · have : 6 * (-(Nat.succ m : ℤ)) + 1 ≤ 0 := by omega
        rw [← Int.cast_abs, abs_of_nonpos this]; push_cast; linarith
    have hle : m ≤ pentIdx (-(m : ℤ)) := by
      have h2 := two_mul_pentIdx (-(m : ℤ))
      nlinarith
    exact mul_le_mul h1 (pow_le_pow_of_le_one hqnn hq.le hle) (by positivity) (by positivity)

private lemma represents_quintupleSeries :
    Represents quintupleSeries
      (fun q => ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k) := by
  intro τ
  set q := Function.Periodic.qParam 1 (τ : ℂ)
  have hq : ‖q‖ < 1 := Function.Periodic.norm_qParam_lt_one one_pos τ.im_pos
  have hsum_k : Summable (fun k : ℤ => ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k) := by
    apply Summable.of_norm
    refine (summable_linear_pent hq).congr fun k => ?_
    rw [norm_mul, norm_pow, Complex.norm_intCast]
  rw [← Function.Injective.hasSum_iff pentIdx_inj (by
    intro n hn
    have hnot : ¬ ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) := by
      rintro ⟨k, hk⟩
      apply hn
      refine ⟨k, ?_⟩
      have h2 := two_mul_pentIdx k
      omega
    rw [coeff_quintupleSeries_of_not hnot, Int.cast_zero, zero_mul])]
  have hcongr : (fun k : ℤ => (quintupleSeries.coeff (pentIdx k) : ℂ) * q ^ pentIdx k) =
      (fun k : ℤ => ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k) := by
    funext k
    rw [coeff_quintupleSeries_of_eq (two_mul_pentIdx k).symm]
  exact hsum_k.hasSum.congr_fun fun k => congrFun hcongr k

private noncomputable def qCoeff (q : ℂ) (m : ℤ) : ℂ :=
  ∑' b : ℤ, (-1 : ℂ) ^ (3 * b - m) * q ^ (jtpTri (2 * b - m) + b ^ 2)

private lemma jtpTri_add_sq_ge (b m : ℤ) :
    0 ≤ jtpTri (2 * b - m) + b ^ 2 := by
  unfold jtpTri
  have h1 : 0 ≤ (2 * b - m) * (2 * b - m - 1) := by
    rcases le_or_gt 1 (2 * b - m) with h | h <;> nlinarith
  have h2 : 0 ≤ (2 * b - m) * (2 * b - m - 1) / 2 := Int.ediv_nonneg h1 (by decide)
  nlinarith

private lemma summable_qCoeff_term {q : ℂ} (hq : ‖q‖ < 1) (m : ℤ) :
    Summable (fun b : ℤ => (-1 : ℂ) ^ (3 * b - m) * q ^ (jtpTri (2 * b - m) + b ^ 2)) := by
  have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
  apply Summable.of_norm
  have hsq : Summable (fun b : ℤ => ‖q‖ ^ (b.natAbs ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hn : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun n => pow_le_pow_of_le_one hqnn hq.le (by nlinarith))
        (summable_geometric_of_lt_one hqnn hq)
    exact ⟨by simpa using hn, by simpa using hn⟩
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hsq
  intro b
  rw [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_zpow]
  have hnn := jtpTri_add_sq_ge b m
  have hle : b.natAbs ^ 2 ≤ (jtpTri (2 * b - m) + b ^ 2).toNat := by
    have h1 : ((b.natAbs ^ 2 : ℕ) : ℤ) ≤ jtpTri (2 * b - m) + b ^ 2 := by
      have hsqeq : ((b.natAbs ^ 2 : ℕ) : ℤ) = b ^ 2 := by
        rw [Nat.cast_pow, sq, sq]; exact Int.natAbs_mul_self
      rw [hsqeq]
      unfold jtpTri
      have h2 : 0 ≤ (2 * b - m) * (2 * b - m - 1) := by
        rcases le_or_gt 1 (2 * b - m) with h | h <;> nlinarith
      linarith [Int.ediv_nonneg h2 (by decide : (0 : ℤ) ≤ 2)]
    omega
  rw [← Int.toNat_of_nonneg hnn, zpow_natCast]
  exact pow_le_pow_of_le_one hqnn hq.le hle

private lemma neg_one_zpow_add_two (k : ℤ) : (-1 : ℂ) ^ (k + 2) = (-1 : ℂ) ^ k := by
  rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
  norm_num

private lemma neg_one_zpow_neg (k : ℤ) : (-1 : ℂ) ^ (-k) = (-1 : ℂ) ^ k := by
  rw [zpow_neg, inv_eq_iff_eq_inv]
  have h : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), ← two_mul, zpow_mul]
    norm_num
  exact eq_inv_of_mul_eq_one_left h

private lemma qCoeff_add_three {q : ℂ} (hq0 : q ≠ 0) (m : ℤ) :
    qCoeff q (m + 3) = q ^ (m + 2) * qCoeff q m := by
  unfold qCoeff
  rw [← tsum_mul_left]
  rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
  congr 1; funext b
  have hexp : jtpTri (2 * (b + 1) - (m + 3)) + (b + 1) ^ 2 =
      (m + 2) + (jtpTri (2 * b - m) + b ^ 2) := by
    unfold jtpTri
    have h1 : 2 * (b + 1) - (m + 3) = (2 * b - m) - 1 := by ring
    rw [h1]
    have h2 : ((2 * b - m) - 1) * ((2 * b - m) - 1 - 1) =
        (2 * b - m) * (2 * b - m - 1) - 2 * (2 * b - m - 1) := by ring
    rw [h2]
    have hdiv : ((2 * b - m) * (2 * b - m - 1) - 2 * (2 * b - m - 1)) / 2 =
        (2 * b - m) * (2 * b - m - 1) / 2 - (2 * b - m - 1) := by omega
    rw [hdiv]; ring
  have hsign : 3 * (b + 1) - (m + 3) = 3 * b - m := by ring
  simp only [Equiv.coe_addRight]
  rw [hsign, hexp, zpow_add₀ hq0]
  ring

private lemma qCoeff_neg {q : ℂ} (m : ℤ) :
    qCoeff q (-m) = -qCoeff q (m - 1) := by
  unfold qCoeff
  rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; funext b
  have hexp : jtpTri (2 * (-b) - (-m)) + (-b) ^ 2 =
      jtpTri (2 * b - (m - 1)) + b ^ 2 := by
    unfold jtpTri
    have h1 : (2 * -b - -m) * (2 * -b - -m - 1) =
        (2 * b - (m - 1)) * (2 * b - (m - 1) - 1) := by ring
    rw [h1]; ring
  have hsign : (-1 : ℂ) ^ (3 * (-b) - (-m)) = -((-1 : ℂ) ^ (3 * b - (m - 1))) := by
    have h1 : 3 * (-b) - (-m) = -(3 * b - m) := by ring
    have h2 : 3 * b - m = (3 * b - (m - 1)) - 1 := by ring
    rw [h1, neg_one_zpow_neg, h2, zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one,
      div_neg, div_one]
  dsimp [Equiv.neg]
  rw [hexp, hsign]
  ring

private lemma qCoeff_three_mul {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) :
    qCoeff q (3 * k) = q ^ (pentIdx k) * qCoeff q 0 := by
  have hstep : ∀ n : ℕ, qCoeff q (3 * (n : ℤ)) = q ^ (pentIdx (n : ℤ)) * qCoeff q 0 := by
    intro n
    induction n with
    | zero => simp [pentIdx]
    | succ n ih =>
      have h1 : 3 * ((n + 1 : ℕ) : ℤ) = 3 * (n : ℤ) + 3 := by push_cast; ring
      rw [h1, qCoeff_add_three hq0, ih, ← mul_assoc, ← zpow_natCast q, ← zpow_add₀ hq0,
        ← zpow_natCast q]
      congr 2
      have h2 := two_mul_pentIdx ((n + 1 : ℕ) : ℤ)
      have h3 := two_mul_pentIdx (n : ℤ)
      push_cast at h2 ⊢
      nlinarith
  have hneg : ∀ n : ℕ, qCoeff q (3 * (-(n : ℤ))) = q ^ (pentIdx (-(n : ℤ))) * qCoeff q 0 := by
    intro n
    induction n with
    | zero => simp [pentIdx]
    | succ n ih =>
      have h1 : 3 * (-(n : ℤ)) = 3 * (-((n + 1 : ℕ) : ℤ)) + 3 := by push_cast; ring
      have hrec := qCoeff_add_three hq0 (3 * (-((n + 1 : ℕ) : ℤ)))
      rw [← h1, ih] at hrec
      have hqne : q ^ (3 * (-((n + 1 : ℕ) : ℤ)) + 2) ≠ 0 := zpow_ne_zero _ hq0
      apply mul_left_cancel₀ hqne
      rw [← hrec, ← mul_assoc, ← zpow_natCast q (pentIdx (-(n : ℤ))),
        ← zpow_natCast q (pentIdx (-((n + 1 : ℕ) : ℤ))), ← zpow_add₀ hq0]
      congr 2
      have h2 := two_mul_pentIdx (-((n + 1 : ℕ) : ℤ))
      have h3 := two_mul_pentIdx (-(n : ℤ))
      push_cast at h2 ⊢
      nlinarith
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hstep n
  · exact hneg n

private lemma qCoeff_three_mul_add_one {q : ℂ} (hq0 : q ≠ 0) (k : ℤ) :
    qCoeff q (3 * k + 1) = 0 := by
  have h1 : qCoeff q 1 = 0 := by
    have ha := qCoeff_add_three hq0 (-2)
    have hb := qCoeff_neg (q := q) 2
    norm_num at ha hb
    have hsum : (2 : ℂ) * qCoeff q 1 = 0 := by linear_combination ha + hb
    exact (mul_eq_zero.mp hsum).resolve_left (by norm_num)
  have hpos : ∀ n : ℕ, qCoeff q (3 * (n : ℤ) + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have h2 : 3 * ((n + 1 : ℕ) : ℤ) + 1 = (3 * (n : ℤ) + 1) + 3 := by push_cast; ring
      rw [h2, qCoeff_add_three hq0, ih, mul_zero]
  have hneg : ∀ n : ℕ, qCoeff q (3 * (-(n : ℤ)) + 1) = 0 := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih =>
      have h2 : 3 * (-(n : ℤ)) + 1 = (3 * (-((n + 1 : ℕ) : ℤ)) + 1) + 3 := by push_cast; ring
      have hrec := qCoeff_add_three hq0 (3 * (-((n + 1 : ℕ) : ℤ)) + 1)
      rw [← h2, ih] at hrec
      exact (mul_eq_zero.mp hrec.symm).resolve_left (zpow_ne_zero _ hq0)
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · exact hpos n
  · exact hneg n

private lemma qCoeff_zero_eq_E2 {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    qCoeff q 0 = E q 2 := by
  have hq6_0 : q ^ 6 ≠ 0 := pow_ne_zero 6 hq0
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq6_lt : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hq2_lt : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hj := jtpHub_hasSum (q ^ 6) (q ^ 2) hq6_0 hq2_0 hq6_lt
  have htsum : qCoeff q 0 = ∑' b : ℤ, jtpTheta (q ^ 6) (q ^ 2) b := by
    unfold qCoeff jtpTheta
    congr 1; funext b
    have hsign : (-1 : ℂ) ^ (3 * b - 0) = (-1 : ℂ) ^ b := by
      rw [sub_zero, show (3 : ℤ) * b = b + 2 * b by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]
      norm_num
    have hexp : jtpTri (2 * b - 0) + b ^ 2 = 6 * jtpTri b + 2 * b := by
      unfold jtpTri
      have h1 : 2 * b - 0 = 2 * b := sub_zero _
      rw [h1]
      have h2 : 2 * b * (2 * b - 1) / 2 = b * (2 * b - 1) := by
        rw [mul_assoc, Int.mul_ediv_cancel_left _ (by decide)]
      have h3 : 6 * (b * (b - 1) / 2) = 3 * (b * (b - 1)) := by
        have hev : (2 : ℤ) ∣ b * (b - 1) := by
          rcases Int.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · exact ⟨m * (m + m - 1), by ring⟩
          · exact ⟨(2 * m + 1) * m, by ring⟩
        have hc := Int.mul_ediv_cancel' hev
        linarith
      rw [h2, h3]; ring
    rw [hsign, hexp, zpow_add₀ hq0, mul_assoc]
    congr 1
    rw [← zpow_natCast q 6, ← zpow_mul, ← zpow_natCast q 2, ← zpow_mul]
    simp [mul_comm]
  rw [htsum, hj.tsum_eq]
  have hprod_eq : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, jtpHub (q ^ 6) (q ^ 2) n) =
        ∏ m ∈ Finset.range (3 * N), (1 - (q ^ 2) ^ (m + 1)) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, ih, show 3 * (N + 1) = 3 * N + 3 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_succ]
      unfold jtpHub
      have h1 : (q ^ 6) ^ (N + 1) = (q ^ 2) ^ (3 * N + 2 + 1) := by rw [← pow_mul, ← pow_mul]; ring
      have h2 : q ^ 2 * (q ^ 6) ^ N = (q ^ 2) ^ (3 * N + 1) := by
        rw [← pow_mul, ← pow_mul]; ring
      have h3 : (q ^ 2)⁻¹ * (q ^ 6) ^ (N + 1) = (q ^ 2) ^ (3 * N + 1 + 1) := by
        have : q ^ 2 * ((q ^ 2)⁻¹ * (q ^ 6) ^ (N + 1)) = q ^ 2 * (q ^ 2) ^ (3 * N + 1 + 1) := by
          rw [mul_inv_cancel_left₀ hq2_0, ← pow_mul, ← pow_mul]; ring
        exact mul_left_cancel₀ hq2_0 this
      rw [h3, h1, h2]; ring
  have hm : Multipliable (jtpHub (q ^ 6) (q ^ 2)) :=
    ((hasProd_eulerFunction hq6_lt).multipliable.mul (jtpHub_u1 (q ^ 6) (q ^ 2) hq6_lt)).mul
      (jtpHub_u2 (q ^ 6) (q ^ 2) hq6_lt)
  have ht1 : Filter.Tendsto (fun N : ℕ => ∏ n ∈ Finset.range N, jtpHub (q ^ 6) (q ^ 2) n)
      Filter.atTop (nhds (∏' n : ℕ, jtpHub (q ^ 6) (q ^ 2) n)) :=
    hm.hasProd.tendsto_prod_nat
  have ht2 : Filter.Tendsto (fun N : ℕ => ∏ m ∈ Finset.range (3 * N), (1 - (q ^ 2) ^ (m + 1)))
      Filter.atTop (nhds (E q 2)) := by
    unfold E
    exact (hasProd_eulerFunction hq2_lt).tendsto_prod_nat.comp
      (Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 3 * N by omega) Filter.tendsto_id)
  exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hprod_eq N).symm)

private lemma E2_mul_theta_sq_eq_E1_sq {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    E q 2 * (∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2)) = E q 1 ^ 2 := by
  have hq2_0 : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
  have hq2_lt : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by decide)
  have hj := jtpHub_hasSum (q ^ 2) q hq2_0 hq0 hq2_lt
  have htsum : (∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2)) = ∑' b : ℤ, jtpTheta (q ^ 2) q b := by
    unfold jtpTheta
    congr 1; funext b
    rw [mul_assoc, ← zpow_natCast q 2, ← zpow_mul, ← zpow_add₀ hq0]
    congr 2
    unfold jtpTri
    have hev : (2 : ℤ) ∣ b * (b - 1) := by
      rcases Int.even_or_odd b with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m - 1), by ring⟩
      · exact ⟨(2 * m + 1) * m, by ring⟩
    have hc := Int.mul_ediv_cancel' hev
    push_cast; linarith
  rw [htsum, hj.tsum_eq]
  have hm : Multipliable (jtpHub (q ^ 2) q) :=
    ((hasProd_eulerFunction hq2_lt).multipliable.mul (jtpHub_u1 (q ^ 2) q hq2_lt)).mul
      (jtpHub_u2 (q ^ 2) q hq2_lt)
  have ht1 : Filter.Tendsto
      (fun N : ℕ => (∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) *
        (∏ n ∈ Finset.range N, jtpHub (q ^ 2) q n))
      Filter.atTop (nhds (E q 2 * ∏' n : ℕ, jtpHub (q ^ 2) q n)) :=
    (hasProd_eulerFunction hq2_lt).tendsto_prod_nat.mul hm.hasProd.tendsto_prod_nat
  have hprod_eq : ∀ N : ℕ,
      (∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) *
        (∏ n ∈ Finset.range N, jtpHub (q ^ 2) q n) =
        (∏ m ∈ Finset.range (2 * N), (1 - q ^ (m + 1))) ^ 2 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.prod_range_succ, Finset.prod_range_succ,
        show 2 * (N + 1) = 2 * N + 2 by omega,
        Finset.prod_range_succ, Finset.prod_range_succ]
      have hre : (∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) * (1 - (q ^ 2) ^ (N + 1)) *
          ((∏ n ∈ Finset.range N, jtpHub (q ^ 2) q n) * jtpHub (q ^ 2) q N) =
          ((∏ n ∈ Finset.range N, (1 - (q ^ 2) ^ (n + 1))) *
            (∏ n ∈ Finset.range N, jtpHub (q ^ 2) q n)) *
          ((1 - (q ^ 2) ^ (N + 1)) * jtpHub (q ^ 2) q N) := by ring
      rw [hre, ih]
      unfold jtpHub
      have h1 : (q ^ 2) ^ (N + 1) = q ^ (2 * N + 1 + 1) := by rw [← pow_mul]; ring
      have h2 : q * (q ^ 2) ^ N = q ^ (2 * N + 1) := by rw [← pow_mul]; ring
      have h3 : q⁻¹ * (q ^ 2) ^ (N + 1) = q ^ (2 * N + 1) := by
        have : q * (q⁻¹ * (q ^ 2) ^ (N + 1)) = q * q ^ (2 * N + 1) := by
          rw [mul_inv_cancel_left₀ hq0, ← pow_mul]; ring
        exact mul_left_cancel₀ hq0 this
      rw [h3, h1, h2]; ring
  have ht2 : Filter.Tendsto
      (fun N : ℕ => (∏ m ∈ Finset.range (2 * N), (1 - q ^ (m + 1))) ^ 2)
      Filter.atTop (nhds (E q 1 ^ 2)) := by
    have hE1 : E q 1 = eulerFunction q := by unfold E; rw [pow_one]
    rw [hE1]
    exact ((hasProd_eulerFunction hq).tendsto_prod_nat.comp
      (Filter.tendsto_atTop_mono (fun N : ℕ => show N ≤ 2 * N by omega) Filter.tendsto_id)).pow 2
  exact tendsto_nhds_unique ht1 (ht2.congr fun N => (hprod_eq N).symm)

private lemma jacobi_cube_tsum_eq_E1_cube {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' a : ℕ, (-1 : ℂ) ^ a * (2 * (a : ℂ) + 1) * q ^ (a * (a + 1) / 2)) = E q 1 ^ 3 := by
  have hrep : Represents jacobiCubeSeries (fun q => E q 1 ^ 3) := by
    rw [← pentagonalSeries_pow_three, ← qEulerProduct_one_eq]
    exact (represents_euler 1 one_ne_zero).pow 3
  have him : 0 < (Complex.log q / (2 * Real.pi * Complex.I)).im := by
    have hlog : Real.log ‖q‖ < 0 := Real.log_neg (norm_pos_iff.mpr hq0) hq
    have hpi : (0 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    have hdiv : Complex.log q / (2 * Real.pi * Complex.I) =
        -(Complex.log q * Complex.I) / (2 * Real.pi) := by
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      have hp : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast hpi.ne'
      field_simp [hI, hp]
      rw [Complex.I_sq]
      ring
    rw [hdiv, show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_im, Complex.neg_im, Complex.mul_I_im, Complex.log_re]
    exact div_pos (neg_pos.mpr hlog) hpi
  let τ : UpperHalfPlane := ⟨Complex.log q / (2 * Real.pi * Complex.I), him⟩
  have hqτ : Function.Periodic.qParam 1 (τ : ℂ) = q := by
    rw [Function.Periodic.qParam]
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hexp : 2 * ↑Real.pi * Complex.I * (τ : ℂ) / ↑(1 : ℝ) = Complex.log q := by
      dsimp [τ]; field_simp [hpi]
    rw [hexp, Complex.exp_log hq0]
  have hs := hrep τ
  rw [hqτ] at hs
  have hinj : Function.Injective (fun a : ℕ => (a + 1).choose 2) := by
    intro a b h
    have ha : (a + 1).choose 2 = a * (a + 1) / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
    have hb : (b + 1).choose 2 = b * (b + 1) / 2 := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
    have ha2 : 2 * (a * (a + 1) / 2) = a * (a + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self a).two_dvd
    have hb2 : 2 * (b * (b + 1) / 2) = b * (b + 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_succ_self b).two_dvd
    nlinarith
  have hs' : HasSum (fun a : ℕ => (jacobiCubeSeries.coeff ((a + 1).choose 2) : ℂ) *
      q ^ ((a + 1).choose 2)) (E q 1 ^ 3) :=
    (Function.Injective.hasSum_iff hinj (by
      intro n hn
      have hnot : ∀ a : ℕ, (a + 1).choose 2 ≠ n := fun a h => hn ⟨a, h⟩
      rw [coeff_jacobiCubeSeries_eq_zero hnot, Int.cast_zero, zero_mul])).mpr hs
  rw [← hs'.tsum_eq]
  congr 1; funext a
  rw [coeff_jacobiCubeSeries_triangle, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]
  push_cast; ring

private lemma jtpTheta_sq_eq {q z : ℂ} (hq0 : q ≠ 0) (b : ℤ) :
    jtpTheta (q ^ 2) (z ^ 2 * q) b = (-1 : ℂ) ^ b * q ^ (b ^ 2) * z ^ (2 * b) := by
  unfold jtpTheta
  rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast z 2, ← zpow_mul]
  simp only [Nat.cast_ofNat]
  have hexp : 2 * jtpTri b + b = b ^ 2 := by
    unfold jtpTri
    have hev : (2 : ℤ) ∣ b * (b - 1) := by
      rcases Int.even_or_odd b with ⟨t, rfl⟩ | ⟨t, rfl⟩
      · exact ⟨t * (t + t - 1), by ring⟩
      · exact ⟨(2 * t + 1) * t, by ring⟩
    have hc := Int.mul_ediv_cancel' hev
    linarith
  rw [show (-1 : ℂ) ^ b * q ^ (2 * jtpTri b) * (z ^ (2 * b) * q ^ b) =
      (-1 : ℂ) ^ b * (q ^ (2 * jtpTri b) * q ^ b) * z ^ (2 * b) by ring,
    ← zpow_add₀ hq0, hexp]

private lemma summable_norm_jtpTheta_sq {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : ‖z‖ = 1) :
    Summable (fun b : ℤ => ‖jtpTheta (q ^ 2) (z ^ 2 * q) b‖) := by
  have hsq : Summable (fun b : ℤ => ‖q‖ ^ (b.natAbs ^ 2)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hn : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) :=
      Summable.of_nonneg_of_le (fun _ => by positivity)
        (fun n => pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
        (summable_geometric_of_lt_one (norm_nonneg q) hq)
    exact ⟨by simpa using hn, by simpa using hn⟩
  refine hsq.congr fun b => ?_
  rw [jtpTheta_sq_eq hq0, norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_zpow, norm_zpow, hz, one_zpow, mul_one, ← zpow_natCast ‖q‖ (b.natAbs ^ 2)]
  congr 1
  rw [Nat.cast_pow, sq, sq]; exact Int.natAbs_mul_self

private lemma quint_prod_term_e {q z : ℂ} (hq0 : q ≠ 0) (hz0 : z ≠ 0) (m b : ℤ) :
    jtpTheta q z⁻¹ (2 * b - m) * jtpTheta (q ^ 2) (z ^ 2 * q) b =
      (-1 : ℂ) ^ (3 * b - m) * q ^ (jtpTri (2 * b - m) + b ^ 2) * z ^ m := by
  rw [jtpTheta_sq_eq hq0]
  unfold jtpTheta
  have hsign : (-1 : ℂ) ^ (2 * b - m) * (-1 : ℂ) ^ b = (-1 : ℂ) ^ (3 * b - m) := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
    congr 1; ring
  have hzpow : (z⁻¹) ^ (2 * b - m) * z ^ (2 * b) = z ^ m := by
    rw [inv_zpow, ← zpow_neg, ← zpow_add₀ hz0]
    congr 1; ring
  have hqpow : q ^ jtpTri (2 * b - m) * q ^ (b ^ 2) = q ^ (jtpTri (2 * b - m) + b ^ 2) := by
    rw [← zpow_add₀ hq0]
  calc (-1 : ℂ) ^ (2 * b - m) * q ^ jtpTri (2 * b - m) * (z⁻¹) ^ (2 * b - m) *
          ((-1 : ℂ) ^ b * q ^ (b ^ 2) * z ^ (2 * b))
      = ((-1 : ℂ) ^ (2 * b - m) * (-1 : ℂ) ^ b) *
          (q ^ jtpTri (2 * b - m) * q ^ (b ^ 2)) *
          ((z⁻¹) ^ (2 * b - m) * z ^ (2 * b)) := by ring
    _ = (-1 : ℂ) ^ (3 * b - m) * q ^ (jtpTri (2 * b - m) + b ^ 2) * z ^ m := by
        rw [hsign, hqpow, hzpow]

private lemma quint_prod_tsum_qCoeff {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : ‖z‖ = 1) :
    (∑' a : ℤ, jtpTheta q z⁻¹ a) * (∑' b : ℤ, jtpTheta (q ^ 2) (z ^ 2 * q) b) =
      ∑' m : ℤ, qCoeff q m * z ^ m ∧ Summable (fun m : ℤ => qCoeff q m * z ^ m) := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; norm_num at hz
  have hsa : Summable (fun a => ‖jtpTheta q z⁻¹ a‖) :=
    summable_norm_jtpTheta (by rw [norm_inv, hz, inv_one]) hq
  have hsb : Summable (fun b => ‖jtpTheta (q ^ 2) (z ^ 2 * q) b‖) :=
    summable_norm_jtpTheta_sq hq0 hq hz
  have hprod : Summable (fun p : ℤ × ℤ =>
      jtpTheta q z⁻¹ p.1 * jtpTheta (q ^ 2) (z ^ 2 * q) p.2) := by
    apply Summable.of_norm
    refine (hsa.mul_of_nonneg hsb (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).congr fun p => ?_
    exact (norm_mul _ _).symm
  let e : (Σ _ : ℤ, ℤ) ≃ ℤ × ℤ :=
    { toFun := fun p => (2 * p.2 - p.1, p.2)
      invFun := fun p => ⟨2 * p.2 - p.1, p.2⟩
      left_inv := fun ⟨m, b⟩ => by dsimp; congr 1; ring
      right_inv := fun ⟨a, b⟩ => Prod.ext (by dsimp; ring) rfl }
  have hS : HasSum (fun p : Σ _ : ℤ, ℤ =>
      jtpTheta q z⁻¹ (2 * p.2 - p.1) * jtpTheta (q ^ 2) (z ^ 2 * q) p.2)
      ((∑' a : ℤ, jtpTheta q z⁻¹ a) * (∑' b : ℤ, jtpTheta (q ^ 2) (z ^ 2 * q) b)) := by
    have h1 : HasSum (fun p : ℤ × ℤ => jtpTheta q z⁻¹ p.1 * jtpTheta (q ^ 2) (z ^ 2 * q) p.2)
        ((∑' a : ℤ, jtpTheta q z⁻¹ a) * (∑' b : ℤ, jtpTheta (q ^ 2) (z ^ 2 * q) b)) := by
      rw [tsum_mul_tsum_of_summable_norm hsa hsb]
      exact hprod.hasSum
    exact e.hasSum_iff.mpr h1
  have hfib : ∀ m : ℤ, HasSum (fun b : ℤ =>
      jtpTheta q z⁻¹ (2 * b - m) * jtpTheta (q ^ 2) (z ^ 2 * q) b) (qCoeff q m * z ^ m) := by
    intro m
    have hs := ((summable_qCoeff_term hq m).mul_right (z ^ m)).hasSum
    rw [tsum_mul_right] at hs
    exact hs.congr_fun fun b => quint_prod_term_e hq0 hz0 m b
  have houter : HasSum (fun m : ℤ => qCoeff q m * z ^ m)
      ((∑' a : ℤ, jtpTheta q z⁻¹ a) * (∑' b : ℤ, jtpTheta (q ^ 2) (z ^ 2 * q) b)) :=
    hS.sigma hfib
  exact ⟨houter.tsum_eq.symm, houter.summable⟩

private lemma quint_prod_tsum_eq {q z : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hz : ‖z‖ = 1) :
    (∑' a : ℤ, jtpTheta q z⁻¹ a) * (∑' b : ℤ, jtpTheta (q ^ 2) (z ^ 2 * q) b) =
      E q 2 * ∑' k : ℤ, (z ^ (3 * k) - z ^ (-3 * k - 1)) * q ^ pentIdx k := by
  obtain ⟨htsum_m, hsm⟩ := quint_prod_tsum_qCoeff hq0 hq hz
  rw [htsum_m]
  let g : ℤ × Fin 3 ≃ ℤ :=
    { toFun := fun p =>
        match p.2 with
        | ⟨0, _⟩ => 3 * p.1
        | ⟨1, _⟩ => 3 * p.1 + 1
        | ⟨2, _⟩ => -3 * p.1 - 1
      invFun := fun m =>
        if m % 3 = 0 then (m / 3, 0)
        else if m % 3 = 1 then (m / 3, 1)
        else (-(m / 3) - 1, 2)
      left_inv := by
        rintro ⟨k, ⟨r, hr⟩⟩
        interval_cases r <;> (ext <;> dsimp <;> split_ifs <;> first | rfl | omega)
      right_inv := by
        intro m
        have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
        rcases hm with h | h | h <;> simp [h] <;> omega }
  rw [← g.tsum_eq]
  have hsg : Summable (fun p : ℤ × Fin 3 => qCoeff q (g p) * z ^ (g p)) :=
    hsm.comp_injective g.injective
  rw [hsg.tsum_prod' (fun _ => Summable.of_finite), ← tsum_mul_left]
  congr 1; funext k
  rw [tsum_fintype, Fin.sum_univ_three]
  dsimp [g]
  rw [qCoeff_three_mul hq0 k, qCoeff_three_mul_add_one hq0 k, zero_mul, add_zero]
  have hneg : qCoeff q (-3 * k - 1) = -(q ^ pentIdx k * qCoeff q 0) := by
    have h1 : -3 * k - 1 = -(3 * k + 1) := by ring
    rw [h1, qCoeff_neg, show 3 * k + 1 - 1 = 3 * k by ring, qCoeff_three_mul hq0 k]
  rw [hneg, qCoeff_zero_eq_E2 hq0 hq]
  ring

private lemma geom_quot_zpow {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ 1) (a : ℤ) (n : ℕ) :
    (z ^ a - z ^ (a - (n : ℤ))) / (1 - z⁻¹) =
      z ^ a * ∑ j ∈ Finset.range n, (z⁻¹) ^ j := by
  have hne : (1 : ℂ) - z⁻¹ ≠ 0 := by
    intro h
    have : z⁻¹ = 1 := by linear_combination -h
    exact hz1 (inv_eq_one.mp this)
  rw [div_eq_iff hne]
  have hgeom : (∑ j ∈ Finset.range n, (z⁻¹) ^ j) * (1 - z⁻¹) = 1 - (z⁻¹) ^ n := by
    have h := geom_sum_mul (z⁻¹) n
    linear_combination -h
  calc z ^ a - z ^ (a - (n : ℤ))
      = z ^ a * (1 - (z⁻¹) ^ n) := by
        rw [zpow_sub₀ hz0, inv_pow, ← zpow_natCast z n, mul_sub, mul_one, div_eq_mul_inv]
    _ = z ^ a * ((∑ j ∈ Finset.range n, (z⁻¹) ^ j) * (1 - z⁻¹)) := by rw [hgeom]
    _ = z ^ a * (∑ j ∈ Finset.range n, (z⁻¹) ^ j) * (1 - z⁻¹) := by ring

private lemma quintuple_analytic {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    E q 1 ^ 5 = E q 2 ^ 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k := by
  let zSeq : ℕ → ℂ := fun N => Complex.exp ((((N + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)
  have hz_norm : ∀ N : ℕ, ‖zSeq N‖ = 1 := fun N => Complex.norm_exp_ofReal_mul_I _
  have hz_ne0 : ∀ N : ℕ, zSeq N ≠ 0 := fun N => Complex.exp_ne_zero _
  have hz_ne1 : ∀ N : ℕ, zSeq N ≠ 1 := by
    intro N h
    dsimp [zSeq] at h
    rw [Complex.exp_eq_one_iff] at h
    obtain ⟨m, hm⟩ := h
    have hpi_ne : Complex.I ≠ 0 := Complex.I_ne_zero
    have h1 : (((N + 2 : ℝ)⁻¹ : ℝ) : ℂ) = ((m * (2 * Real.pi) : ℝ) : ℂ) := by
      apply mul_right_cancel₀ hpi_ne
      push_cast at hm ⊢; linear_combination hm
    have hR : ((N : ℝ) + 2)⁻¹ = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast h1
    have hpos : (0 : ℝ) < ((N : ℝ) + 2)⁻¹ := by positivity
    have hlt1 : ((N : ℝ) + 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    have h2pi : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
    rcases lt_trichotomy m 0 with hmneg | rfl | hmpos
    · have : (m : ℝ) * (2 * Real.pi) < 0 :=
        mul_neg_of_neg_of_pos (by exact_mod_cast hmneg) (by linarith)
      linarith
    · simp at hR; linarith
    · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
      nlinarith
  have hz_tend : Filter.Tendsto zSeq Filter.atTop (nhds (1 : ℂ)) := by
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 2)⁻¹) Filter.atTop (nhds (0 : ℝ)) := by
      have hadd : Filter.Tendsto (fun N : ℕ => (N : ℝ) + 2) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add (tendsto_const_nhds (x := (2 : ℝ)))
      exact tendsto_inv_atTop_zero.comp hadd
    have h0c : Filter.Tendsto (fun N : ℕ => (((N + 2 : ℝ)⁻¹ : ℝ) : ℂ) * Complex.I)
        Filter.atTop (nhds (0 : ℂ)) := by
      have := (Complex.continuous_ofReal.tendsto 0 |>.comp h0).mul_const Complex.I
      simpa using this
    have hexp := (Complex.continuous_exp.tendsto 0).comp h0c
    simpa [zSeq, Function.comp_def] using hexp
  have hzinv_tend : Filter.Tendsto (fun N => (zSeq N)⁻¹) Filter.atTop (nhds (1 : ℂ)) := by
    simpa using hz_tend.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  have hgeom_tend : ∀ m : ℕ,
      Filter.Tendsto (fun N => ∑ j ∈ Finset.range m, ((zSeq N)⁻¹) ^ j)
        Filter.atTop (nhds (m : ℂ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      have h1 := ih.add (hzinv_tend.pow m)
      simpa [Nat.cast_add, Nat.cast_one] using h1
  -- Limit of RHS / (1 - z⁻¹)
  let rTerm : ℕ → ℤ → ℂ := fun N k =>
    ((zSeq N ^ (3 * k) - zSeq N ^ (-3 * k - 1)) / (1 - (zSeq N)⁻¹)) * q ^ pentIdx k
  have hr_lim : Filter.Tendsto
      (fun N => E q 2 * ∑' k : ℤ, rTerm N k)
      Filter.atTop
      (nhds (E q 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k)) := by
    apply Filter.Tendsto.const_mul
    refine tendsto_tsum_of_dominated_convergence (summable_linear_pent hq) ?_ ?_
    · intro k
      apply Filter.Tendsto.mul_const
      by_cases hk : 0 ≤ k
      · let m : ℕ := (6 * k + 1).toNat
        have hm : (m : ℤ) = 6 * k + 1 := Int.toNat_of_nonneg (by omega)
        have hcongr : ∀ N, (zSeq N ^ (3 * k) - zSeq N ^ (-3 * k - 1)) / (1 - (zSeq N)⁻¹) =
            zSeq N ^ (3 * k) * ∑ j ∈ Finset.range m, ((zSeq N)⁻¹) ^ j := by
          intro N
          have heq : 3 * k - (m : ℤ) = -3 * k - 1 := by omega
          rw [← heq]
          exact geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (3 * k) m
        simp_rw [hcongr]
        have h1 : Filter.Tendsto (fun N => zSeq N ^ (3 * k)) Filter.atTop (nhds (1 : ℂ)) := by
          simpa using hz_tend.zpow₀ (3 * k) (Or.inl (by norm_num : (1 : ℂ) ≠ 0))
        have h3 := h1.mul (hgeom_tend m)
        simpa [show ((m : ℂ)) = ((6 * k + 1 : ℤ) : ℂ) by exact_mod_cast hm] using h3
      · let m : ℕ := (-6 * k - 1).toNat
        have hm : (m : ℤ) = -6 * k - 1 := Int.toNat_of_nonneg (by omega)
        have hcongr : ∀ N, (zSeq N ^ (3 * k) - zSeq N ^ (-3 * k - 1)) / (1 - (zSeq N)⁻¹) =
            -(zSeq N ^ (-3 * k - 1) * ∑ j ∈ Finset.range m, ((zSeq N)⁻¹) ^ j) := by
          intro N
          have heq : (-3 * k - 1) - (m : ℤ) = 3 * k := by omega
          have hsub : zSeq N ^ (3 * k) - zSeq N ^ (-3 * k - 1) =
              -(zSeq N ^ (-3 * k - 1) - zSeq N ^ ((-3 * k - 1) - (m : ℤ))) := by
            rw [heq]; ring
          rw [hsub, neg_div, geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (-3 * k - 1) m]
        simp_rw [hcongr]
        have h1 : Filter.Tendsto (fun N => zSeq N ^ (-3 * k - 1)) Filter.atTop (nhds (1 : ℂ)) := by
          simpa using hz_tend.zpow₀ (-3 * k - 1) (Or.inl (by norm_num : (1 : ℂ) ≠ 0))
        have h3 := (h1.mul (hgeom_tend m)).neg
        have hcast : -(m : ℂ) = ((6 * k + 1 : ℤ) : ℂ) := by
          have : -(m : ℤ) = 6 * k + 1 := by omega
          exact_mod_cast this
        simpa [hcast] using h3
    · filter_upwards with N k
      dsimp [rTerm]
      rw [norm_mul, norm_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      by_cases hk : 0 ≤ k
      · let m : ℕ := (6 * k + 1).toNat
        have hm : (m : ℤ) = 6 * k + 1 := Int.toNat_of_nonneg (by omega)
        have heq : 3 * k - (m : ℤ) = -3 * k - 1 := by omega
        rw [← heq, geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (3 * k) m, norm_mul, norm_zpow,
          hz_norm N, one_zpow, one_mul]
        calc ‖∑ j ∈ Finset.range m, ((zSeq N)⁻¹) ^ j‖
            ≤ ∑ j ∈ Finset.range m, ‖((zSeq N)⁻¹) ^ j‖ := norm_sum_le _ _
          _ = (m : ℝ) := by simp [norm_pow, norm_inv, hz_norm N]
          _ = (|(6 * k + 1 : ℤ)| : ℝ) := by
              have : (0 : ℤ) ≤ 6 * k + 1 := by omega
              rw [← Int.cast_abs, abs_of_nonneg this]; exact_mod_cast hm
      · let m : ℕ := (-6 * k - 1).toNat
        have hm : (m : ℤ) = -6 * k - 1 := Int.toNat_of_nonneg (by omega)
        have heq : (-3 * k - 1) - (m : ℤ) = 3 * k := by omega
        have hsub : zSeq N ^ (3 * k) - zSeq N ^ (-3 * k - 1) =
            -(zSeq N ^ (-3 * k - 1) - zSeq N ^ ((-3 * k - 1) - (m : ℤ))) := by
          rw [heq]; ring
        rw [hsub, neg_div, geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (-3 * k - 1) m, norm_neg,
          norm_mul, norm_zpow, hz_norm N, one_zpow, one_mul]
        calc ‖∑ j ∈ Finset.range m, ((zSeq N)⁻¹) ^ j‖
            ≤ ∑ j ∈ Finset.range m, ‖((zSeq N)⁻¹) ^ j‖ := norm_sum_le _ _
          _ = (m : ℝ) := by simp [norm_pow, norm_inv, hz_norm N]
          _ = (|(6 * k + 1 : ℤ)| : ℝ) := by
              have : 6 * k + 1 ≤ 0 := by omega
              have hm' : (m : ℤ) = -(6 * k + 1) := by omega
              rw [← Int.cast_abs, abs_of_nonpos this]; exact_mod_cast hm'
  -- Limit of LHS factor 1 / (1 - z⁻¹)
  let l1Term : ℕ → ℕ → ℂ := fun N a =>
    (-1 : ℂ) ^ a * ((zSeq N ^ (a : ℤ) - zSeq N ^ (-(a : ℤ) - 1)) / (1 - (zSeq N)⁻¹)) *
      q ^ (a * (a + 1) / 2)
  have hl1_eq : ∀ N : ℕ,
      (∑' a : ℤ, jtpTheta q (zSeq N)⁻¹ a) / (1 - (zSeq N)⁻¹) = ∑' a : ℕ, l1Term N a := by
    intro N
    have hsa : Summable (jtpTheta q (zSeq N)⁻¹) :=
      (summable_norm_jtpTheta (by rw [norm_inv, hz_norm N, inv_one]) hq).of_norm
    let e2 : ℕ × Bool ≃ ℤ :=
      { toFun := fun p => if p.2 then -(p.1 : ℤ) else (p.1 : ℤ) + 1
        invFun := fun a => if a ≤ 0 then ((-a).toNat, true) else ((a - 1).toNat, false)
        left_inv := by
          rintro ⟨a, b⟩
          cases b <;> (ext <;> (dsimp; split_ifs <;> first | rfl | omega))
        right_inv := by
          intro a
          by_cases ha : a ≤ 0
          · simp [ha]
          · simp [ha]; omega }
    have hse2 : Summable (fun p : ℕ × Bool => jtpTheta q (zSeq N)⁻¹ (e2 p)) :=
      hsa.comp_injective e2.injective
    rw [← e2.tsum_eq, hse2.tsum_prod' (fun _ => Summable.of_finite)]
    rw [div_eq_mul_inv, ← tsum_mul_right]
    congr 1; funext a
    rw [tsum_fintype, Fintype.sum_bool]
    dsimp [e2, l1Term, jtpTheta]
    have htri1 : jtpTri (-(a : ℤ)) = ((a * (a + 1) / 2 : ℕ) : ℤ) := by
      unfold jtpTri
      have h1 : -(a : ℤ) * (-(a : ℤ) - 1) = ((a * (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h1]; exact (Int.natCast_ediv (a * (a + 1)) 2).symm
    have htri2 : jtpTri ((a : ℤ) + 1) = ((a * (a + 1) / 2 : ℕ) : ℤ) := by
      unfold jtpTri
      have h1 : ((a : ℤ) + 1) * ((a : ℤ) + 1 - 1) = ((a * (a + 1) : ℕ) : ℤ) := by push_cast; ring
      rw [h1]; exact (Int.natCast_ediv (a * (a + 1)) 2).symm
    rw [htri1, htri2, zpow_natCast, neg_one_zpow_neg, zpow_natCast,
      show (-1 : ℂ) ^ ((a : ℤ) + 1) = -((-1 : ℂ) ^ a) by
        rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, zpow_one]; ring,
      inv_zpow, ← zpow_neg, neg_neg, inv_zpow, ← zpow_neg,
      show -((a : ℤ) + 1) = -(a : ℤ) - 1 by ring, div_eq_mul_inv]
    ring
  have hl1_lim : Filter.Tendsto
      (fun N => (∑' a : ℤ, jtpTheta q (zSeq N)⁻¹ a) / (1 - (zSeq N)⁻¹))
      Filter.atTop (nhds (E q 1 ^ 3)) := by
    simp_rw [hl1_eq]
    rw [← jacobi_cube_tsum_eq_E1_cube hq0 hq]
    have hbound : Summable (fun a : ℕ => (2 * (a : ℝ) + 1) * ‖q‖ ^ (a * (a + 1) / 2)) := by
      have hqnn : 0 ≤ ‖q‖ := norm_nonneg q
      have hg : Summable (fun a : ℕ => ‖q‖ ^ a) := summable_geometric_of_lt_one hqnn hq
      have hmg : Summable (fun a : ℕ => (a : ℝ) * ‖q‖ ^ a) := by
        have h1 := summable_pow_mul_geometric_of_norm_lt_one 1
          (show ‖(‖q‖ : ℝ)‖ < 1 by simpa [Real.norm_of_nonneg hqnn] using hq)
        simpa [pow_one] using h1
      have hlin : Summable (fun a : ℕ => (2 * (a : ℝ) + 1) * ‖q‖ ^ a) :=
        ((hmg.mul_left 2).add hg).congr fun a => by ring
      rw [← summable_nat_add_iff 2]
      apply Summable.of_nonneg_of_le (fun _ => by positivity) _
        ((summable_nat_add_iff 2).mpr hlin)
      intro a
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply pow_le_pow_of_le_one hqnn hq.le
      have h1 : 2 * (a + 2) ≤ (a + 2) * (a + 2 + 1) := by nlinarith
      omega
    refine tendsto_tsum_of_dominated_convergence hbound ?_ ?_
    · intro a
      dsimp [l1Term]
      apply Filter.Tendsto.mul_const
      apply Filter.Tendsto.const_mul
      have hcongr : ∀ N, (zSeq N ^ (a : ℤ) - zSeq N ^ (-(a : ℤ) - 1)) / (1 - (zSeq N)⁻¹) =
          zSeq N ^ (a : ℤ) * ∑ j ∈ Finset.range (2 * a + 1), ((zSeq N)⁻¹) ^ j := by
        intro N
        have heq : (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ) = -(a : ℤ) - 1 := by push_cast; ring
        rw [← heq]
        exact geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (a : ℤ) (2 * a + 1)
      simp_rw [hcongr]
      have h1 : Filter.Tendsto (fun N => zSeq N ^ (a : ℤ)) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using hz_tend.zpow₀ (a : ℤ) (Or.inl (by norm_num : (1 : ℂ) ≠ 0))
      simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
        h1.mul (hgeom_tend (2 * a + 1))
    · filter_upwards with N a
      dsimp [l1Term]
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have heq : (a : ℤ) - ((2 * a + 1 : ℕ) : ℤ) = -(a : ℤ) - 1 := by push_cast; ring
      rw [← heq, geom_quot_zpow (hz_ne0 N) (hz_ne1 N) (a : ℤ) (2 * a + 1), norm_mul, norm_zpow,
        hz_norm N, one_zpow, one_mul]
      calc ‖∑ j ∈ Finset.range (2 * a + 1), ((zSeq N)⁻¹) ^ j‖
          ≤ ∑ j ∈ Finset.range (2 * a + 1), ‖((zSeq N)⁻¹) ^ j‖ := norm_sum_le _ _
        _ = 2 * (a : ℝ) + 1 := by
            simp [norm_pow, norm_inv, hz_norm N]
  -- Limit of LHS factor 2
  have hl2_lim : Filter.Tendsto
      (fun N => ∑' b : ℤ, jtpTheta (q ^ 2) (zSeq N ^ 2 * q) b)
      Filter.atTop (nhds (∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2))) := by
    have hsq : Summable (fun b : ℤ => ‖q‖ ^ (b.natAbs ^ 2)) := by
      rw [summable_int_iff_summable_nat_and_neg]
      have hn : Summable (fun n : ℕ => ‖q‖ ^ (n ^ 2)) :=
        Summable.of_nonneg_of_le (fun _ => by positivity)
          (fun n => pow_le_pow_of_le_one (norm_nonneg q) hq.le (by nlinarith))
          (summable_geometric_of_lt_one (norm_nonneg q) hq)
      exact ⟨by simpa using hn, by simpa using hn⟩
    have hterm : ∀ N b, jtpTheta (q ^ 2) (zSeq N ^ 2 * q) b =
        (-1 : ℂ) ^ b * q ^ (b ^ 2) * (zSeq N) ^ (2 * b) := by
      intro N b
      unfold jtpTheta
      rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, ← zpow_natCast (zSeq N) 2, ← zpow_mul]
      simp only [Nat.cast_ofNat]
      have hexp : 2 * jtpTri b + b = b ^ 2 := by
        unfold jtpTri
        have hev : (2 : ℤ) ∣ b * (b - 1) := by
          rcases Int.even_or_odd b with ⟨t, rfl⟩ | ⟨t, rfl⟩
          · exact ⟨t * (t + t - 1), by ring⟩
          · exact ⟨(2 * t + 1) * t, by ring⟩
        have hc := Int.mul_ediv_cancel' hev
        linarith
      rw [show (-1 : ℂ) ^ b * q ^ (2 * jtpTri b) * (zSeq N ^ (2 * b) * q ^ b) =
          (-1 : ℂ) ^ b * (q ^ (2 * jtpTri b) * q ^ b) * zSeq N ^ (2 * b) by ring,
        ← zpow_add₀ hq0, hexp]
    simp_rw [hterm]
    refine tendsto_tsum_of_dominated_convergence hsq ?_ ?_
    · intro b
      have h1 : Filter.Tendsto (fun N => zSeq N ^ (2 * b)) Filter.atTop (nhds (1 : ℂ)) := by
        simpa using hz_tend.zpow₀ (2 * b) (Or.inl (by norm_num : (1 : ℂ) ≠ 0))
      simpa using h1.const_mul ((-1 : ℂ) ^ b * q ^ (b ^ 2))
    · filter_upwards with N b
      rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
        norm_zpow, norm_zpow, hz_norm N, one_zpow, mul_one, ← zpow_natCast ‖q‖ (b.natAbs ^ 2)]
      apply le_of_eq
      congr 1
      rw [Nat.cast_pow, sq, sq]; exact Int.natAbs_mul_self.symm
  -- Equate limits and multiply by E q 2
  have hpoint : ∀ N : ℕ,
      ((∑' a : ℤ, jtpTheta q (zSeq N)⁻¹ a) / (1 - (zSeq N)⁻¹)) *
        (∑' b : ℤ, jtpTheta (q ^ 2) (zSeq N ^ 2 * q) b) =
      E q 2 * ∑' k : ℤ, rTerm N k := by
    intro N
    have hqeq := quint_prod_tsum_eq hq0 hq (hz_norm N)
    rw [div_mul_eq_mul_div, hqeq, mul_div_assoc]
    congr 1
    rw [div_eq_mul_inv, ← tsum_mul_right]
    congr 1; funext k
    dsimp [rTerm]; ring
  have hlim_eq : E q 1 ^ 3 * (∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2)) =
      E q 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k :=
    tendsto_nhds_unique (hl1_lim.mul hl2_lim) (hr_lim.congr fun N => (hpoint N).symm)
  calc E q 1 ^ 5
      = E q 1 ^ 3 * E q 1 ^ 2 := by ring
    _ = E q 1 ^ 3 * (E q 2 * ∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2)) := by
        rw [E2_mul_theta_sq_eq_E1_sq hq0 hq]
    _ = E q 2 * (E q 1 ^ 3 * ∑' b : ℤ, (-1 : ℂ) ^ b * q ^ (b ^ 2)) := by ring
    _ = E q 2 * (E q 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k) := by rw [hlim_eq]
    _ = E q 2 ^ 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k := by ring

private lemma quintuple_product_spec :
    qEulerProduct 1 ^ 5 = qEulerProduct 2 ^ 2 * quintupleSeries := by
  have hL : Represents (qEulerProduct 1 ^ 5) (fun q => E q 1 ^ 5) :=
    (represents_euler 1 one_ne_zero).pow 5
  have hR : Represents (qEulerProduct 2 ^ 2 * quintupleSeries)
      (fun q => E q 2 ^ 2 * ∑' k : ℤ, ((6 * k + 1 : ℤ) : ℂ) * q ^ pentIdx k) :=
    ((represents_euler 2 two_ne_zero).pow 2).mul represents_quintupleSeries
  exact hL.eq_of_eval hR fun _ hq0 hq => quintuple_analytic hq0 hq

/-! ### Theorem 6: `φ₄(10n + 1) mod 5` -/

open sumDistinctPartsModEq_twiceSquare_eq_oddDistinct in
private lemma frob_ten_mul_add_one_mod_five_aux (n : ℕ) :
    (∀ k : ℤ, (n : ℤ) = k * (3 * k + 1) →
      (frobeniusPartitionRepCount 4 (10 * n + 1) : ℤ) ≡ k + 1 [ZMOD 5]) ∧
    ((¬ ∃ k : ℤ, (n : ℤ) = k * (3 * k + 1)) →
      frobeniusPartitionRepCount 4 (10 * n + 1) ≡ 0 [MOD 5]) := by
  let oddS : (ZMod 5)⟦X⟧ :=
    reduceModFive (PowerSeries.mk (fun m => (frobeniusPartitionRepCount 4 (2 * m + 1) : ℤ)))
  have h4_mod : eulerModFive 1 ^ 6 * eulerModFive 4 ^ 2 * eulerModFive 5 ^ 2 * oddS =
      eulerModFive 2 ^ 7 * eulerModFive 10 ^ 2 := by
    have h := congrArg reduceModFive frob_two_dissection_aux.2
    simp only [map_mul, map_pow] at h
    exact h
  have hpsi_mod : reduceModFive triangularThetaSeries * eulerModFive 1 = eulerModFive 2 ^ 2 := by
    have h := congrArg reduceModFive triangularThetaSeries_mul_pentagonal
    simp only [map_mul, map_pow] at h
    rw [← qEulerProduct_eq_expand 2 two_ne_zero, ← qEulerProduct_one_eq] at h
    exact h
  have h2sq_mod : reduceModFive signedTwiceSquare * eulerModFive 4 = eulerModFive 2 ^ 2 := by
    have h := congrArg reduceModFive signedTwiceSquare_mul_euler_four
    simp only [map_mul, map_pow] at h
    exact h
  have h5_1 : eulerModFive 5 = eulerModFive 1 ^ 5 := eulerModFive_five_mul 1 one_ne_zero
  have h10_2 : eulerModFive 10 = eulerModFive 2 ^ 5 := eulerModFive_five_mul 2 two_ne_zero
  have h20_4 : eulerModFive 20 = eulerModFive 4 ^ 5 := eulerModFive_five_mul 4 (by decide)
  have hstep1 : eulerModFive 5 ^ 3 * eulerModFive 20 * oddS =
      eulerModFive 10 ^ 3 * (reduceModFive triangularThetaSeries * eulerModFive 4 ^ 3) := by
    have hmul : eulerModFive 1 * eulerModFive 4 ^ 3 *
        (eulerModFive 1 ^ 6 * eulerModFive 4 ^ 2 * eulerModFive 5 ^ 2 * oddS) =
        eulerModFive 1 * eulerModFive 4 ^ 3 * (eulerModFive 2 ^ 7 * eulerModFive 10 ^ 2) :=
      congrArg (eulerModFive 1 * eulerModFive 4 ^ 3 * ·) h4_mod
    have hL : eulerModFive 1 * eulerModFive 4 ^ 3 *
        (eulerModFive 1 ^ 6 * eulerModFive 4 ^ 2 * eulerModFive 5 ^ 2 * oddS) =
        eulerModFive 1 ^ 2 * (eulerModFive 5 ^ 3 * eulerModFive 20 * oddS) := by
      rw [h5_1, h20_4]; ring
    have hR : eulerModFive 1 * eulerModFive 4 ^ 3 * (eulerModFive 2 ^ 7 * eulerModFive 10 ^ 2) =
        eulerModFive 1 ^ 2 *
          (eulerModFive 10 ^ 3 * (reduceModFive triangularThetaSeries * eulerModFive 4 ^ 3)) := by
      have hpsi2 : eulerModFive 2 ^ 2 = reduceModFive triangularThetaSeries * eulerModFive 1 :=
        hpsi_mod.symm
      rw [h10_2]
      calc eulerModFive 1 * eulerModFive 4 ^ 3 * (eulerModFive 2 ^ 7 * (eulerModFive 2 ^ 5) ^ 2)
          = eulerModFive 1 * eulerModFive 4 ^ 3 * eulerModFive 2 ^ 2 *
              (eulerModFive 2 ^ 5) ^ 3 := by
            ring
        _ = eulerModFive 1 * eulerModFive 4 ^ 3 *
              (reduceModFive triangularThetaSeries * eulerModFive 1) *
                (eulerModFive 2 ^ 5) ^ 3 := by
            rw [hpsi2]
        _ = eulerModFive 1 ^ 2 *
              ((eulerModFive 2 ^ 5) ^ 3 *
                (reduceModFive triangularThetaSeries * eulerModFive 4 ^ 3)) := by ring
    rw [hL, hR] at hmul
    exact mul_left_cancel₀ (pow_ne_zero 2 (eulerModFive_ne 1 one_ne_zero)) hmul
  -- Extract coefficient 5*m from hstep1
  let oddS5 : (ZMod 5)⟦X⟧ := PowerSeries.mk (fun m => oddS.coeff (5 * m))
  have hextract : eulerModFive 1 ^ 3 * eulerModFive 4 * oddS5 =
      eulerModFive 2 ^ 3 * (eulerModFive 1 ^ 3 * reduceModFive signedTwiceSquare) := by
    ext m
    have hA : eulerModFive 5 ^ 3 * eulerModFive 20 =
        expand 5 (by decide) (eulerModFive 1 ^ 3 * eulerModFive 4) := by
      rw [map_mul, map_pow, ← eulerModFive_five_mul_expand 1 one_ne_zero,
        ← eulerModFive_five_mul_expand 4 (by decide)]
    have hB : eulerModFive 10 ^ 3 = expand 5 (by decide) (eulerModFive 2 ^ 3) := by
      rw [map_pow, ← eulerModFive_five_mul_expand 2 two_ne_zero]
    have hcoeff := congrArg (PowerSeries.coeff (5 * m)) hstep1
    rw [hA, hB] at hcoeff
    have hL := expand_mul_extract 5 (by decide) 0 (by decide)
      (eulerModFive 1 ^ 3 * eulerModFive 4) oddS m
    have hR := expand_mul_extract 5 (by decide) 0 (by decide)
      (eulerModFive 2 ^ 3) (reduceModFive triangularThetaSeries * eulerModFive 4 ^ 3) m
    simp only [add_zero] at hL hR
    rw [hL, hR] at hcoeff
    have hR2 : PowerSeries.mk (fun k =>
        (reduceModFive triangularThetaSeries * eulerModFive 4 ^ 3).coeff (5 * k)) =
        eulerModFive 1 ^ 3 * reduceModFive signedTwiceSquare := by
      ext k; simp only [coeff_mk]; exact gaussian_norm_five_coeff k
    rw [hR2] at hcoeff
    exact hcoeff
  have hstep2 : eulerModFive 4 ^ 2 * oddS5 = eulerModFive 2 ^ 5 := by
    have hc := mul_left_cancel₀ (pow_ne_zero 3 (eulerModFive_ne 1 one_ne_zero))
      (show eulerModFive 1 ^ 3 * (eulerModFive 4 * oddS5) =
            eulerModFive 1 ^ 3 * (eulerModFive 2 ^ 3 * reduceModFive signedTwiceSquare) by
        linear_combination hextract)
    have hmul := congrArg (eulerModFive 4 * ·) hc
    calc eulerModFive 4 ^ 2 * oddS5
        = eulerModFive 4 * (eulerModFive 4 * oddS5) := by ring
      _ = eulerModFive 4 * (eulerModFive 2 ^ 3 * reduceModFive signedTwiceSquare) := hmul
      _ = eulerModFive 2 ^ 3 * (reduceModFive signedTwiceSquare * eulerModFive 4) := by ring
      _ = eulerModFive 2 ^ 3 * eulerModFive 2 ^ 2 := by rw [h2sq_mod]
      _ = eulerModFive 2 ^ 5 := by ring
  -- Compare with quintuple_product_spec expanded by 2 and reduced mod 5
  have hquint_mod : eulerModFive 2 ^ 5 =
      eulerModFive 4 ^ 2 * expand 2 (by decide) (reduceModFive quintupleSeries) := by
    have h1 := congrArg (expand 2 (by decide)) quintuple_product_spec
    have h2 := congrArg reduceModFive h1
    simp only [map_mul, map_pow] at h2
    have he1 : reduceModFive (expand 2 (by decide) (qEulerProduct 1)) = eulerModFive 2 := by
      rw [qEulerProduct_one_eq, ← qEulerProduct_eq_expand 2 two_ne_zero]; rfl
    have he2 : reduceModFive (expand 2 (by decide) (qEulerProduct 2)) = eulerModFive 4 := by
      rw [qEulerProduct_eq_expand 2 two_ne_zero, ← expand_mul,
        ← qEulerProduct_eq_expand 4 (by decide)]; rfl
    rw [he1, he2, reduceModFive_expand] at h2
    exact h2
  have hoddS5 : oddS5 = expand 2 (by decide) (reduceModFive quintupleSeries) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (eulerModFive_ne 4 (by decide)))
    rw [hstep2, hquint_mod]
  have hcoeff_n : ((frobeniusPartitionRepCount 4 (10 * n + 1) : ℤ) : ZMod 5) =
      (PowerSeries.expand 2 (by decide) (reduceModFive quintupleSeries)).coeff n := by
    have h := congrArg (PowerSeries.coeff n) hoddS5
    simpa [oddS5, oddS, reduceModFive, show 2 * (5 * n) + 1 = 10 * n + 1 by omega] using h
  constructor
  · intro k hk
    change (frobeniusPartitionRepCount 4 (10 * n + 1) : ℤ) ≡ k + 1 [ZMOD ((5 : ℕ) : ℤ)]
    rw [← ZMod.intCast_eq_intCast_iff, hcoeff_n]
    have h2n : 2 ∣ n := by
      have hev : (2 : ℤ) ∣ k * (3 * k + 1) := pent_int_even k
      rw [← hk] at hev
      exact_mod_cast hev
    obtain ⟨m, rfl⟩ := h2n
    rw [coeff_expand_mul, reduceModFive, coeff_map]
    have hkm : k * (3 * k + 1) = 2 * (m : ℤ) := by omega
    rw [coeff_quintupleSeries_of_eq hkm]
    have h6 : (6 : ZMod 5) = 1 := by decide
    simp only [eq_intCast, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, h6, one_mul]
  · intro hnot
    rw [Nat.ModEq, Nat.zero_mod, ← Nat.dvd_iff_mod_eq_zero, ← ZMod.natCast_eq_zero_iff]
    have hz : ((frobeniusPartitionRepCount 4 (10 * n + 1) : ℤ) : ZMod 5) = 0 := by
      rw [hcoeff_n]
      by_cases h2 : 2 ∣ n
      · obtain ⟨m, rfl⟩ := h2
        rw [coeff_expand_mul, reduceModFive, coeff_map]
        have hnot' : ¬ ∃ k : ℤ, k * (3 * k + 1) = 2 * (m : ℤ) := by
          rintro ⟨k, hk⟩
          exact hnot ⟨k, by omega⟩
        rw [coeff_quintupleSeries_of_not hnot', map_zero]
      · exact coeff_expand_of_not_dvd _ _ _ h2
    exact_mod_cast hz

end FrobeniusPartitionsFourRepetitionsComplete

@[expose] public section

local notation "𝔣" => qEulerProduct

/-- **Initial values of $\varphi_4$.** Let $\varphi_4(n)$ be the number of generalized Frobenius
partitions of $n$ in which each integer appears at most $4$ times in each row. Then
$\varphi_4(0) = 1$ (the empty array) and $\varphi_4(1) = 1$ (the single column with both entries
$0$).

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Section 1 (definition of `φ_k(n)`). -/
public theorem frobeniusPartitionRepCount_four_zero_one :
    frobeniusPartitionRepCount 4 0 = 1 ∧ frobeniusPartitionRepCount 4 1 = 1 := by
  constructor <;> decide +kernel

/-- **$\varphi_4(10n+6)$ is divisible by $5$.** Let $\varphi_4(n)$ be the number of generalized
Frobenius partitions of $n$ in which each integer appears at most $4$ times in each row. For every
natural number $n$, $\varphi_4(10n + 6) \equiv 0 \pmod 5$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 5 (`integers-2025-A17-thm-5`). -/
public theorem frobeniusPartitionRepCount_four_ten_mul_add_six_mod_five (n : ℕ) :
    frobeniusPartitionRepCount 4 (10 * n + 6) ≡ 0 [MOD 5] :=
  FrobeniusPartitionsFourRepetitionsComplete.frob_ten_mul_add_six_mod_five_aux n

/-- **$\varphi_4(10n+1)$ modulo $5$.** Let $\varphi_4(n)$ be the number of generalized Frobenius
partitions of $n$ in which each integer appears at most $4$ times in each row, and let $n$ be a
natural number. If $n = k(3k + 1)$ for an integer $k$, then
$\varphi_4(10n + 1) \equiv k + 1 \pmod 5$; if there is no such integer $k$, then
$\varphi_4(10n + 1) \equiv 0 \pmod 5$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 6 (`integers-2025-A17-thm-6`). -/
public theorem frobeniusPartitionRepCount_four_ten_mul_add_one_mod_five (n : ℕ) :
    (∀ k : ℤ, (n : ℤ) = k * (3 * k + 1) →
        (frobeniusPartitionRepCount 4 (10 * n + 1) : ℤ) ≡ k + 1 [ZMOD 5]) ∧
      ((¬ ∃ k : ℤ, (n : ℤ) = k * (3 * k + 1)) →
        frobeniusPartitionRepCount 4 (10 * n + 1) ≡ 0 [MOD 5]) :=
  FrobeniusPartitionsFourRepetitionsComplete.frob_ten_mul_add_one_mod_five_aux n

/-- **The 2-dissection of the generating function of $\varphi_4$.** Let $\varphi_4(n)$ be the
number of generalized Frobenius partitions of $n$ in which each integer appears at most $4$ times
in each row, and let $f_k = \prod_{m \ge 1} (1 - q^{km})$ in the ring of integer power series in
$q$. Then
$$f_1^{12} f_4^4 f_5 f_{10}^2 \sum_{n \ge 0} \varphi_4(2n)\, q^n =
f_1^3 f_2^{10} f_4^2 f_5^2 f_{10} + 2q f_2^{15} f_5 f_{20}^2 - 8q f_1^5 f_4^{10} f_{10}^3$$
and
$$f_1^6 f_4^2 f_5^2 \sum_{n \ge 0} \varphi_4(2n + 1)\, q^n = f_2^7 f_{10}^2.$$

Dividing by the Euler products on the left gives the quotient forms of the source, for example
$\sum_{n \ge 0} \varphi_4(2n + 1)\, q^n = f_2^7 f_{10}^2 / (f_1^6 f_4^2 f_5^2)$.

Source: Bipul Kumar Sarmah and Satyajit Gayan, *Congruences for F-partitions with 4
Repetitions*, INTEGERS 25 (2025), Article A17, Theorem 1, eqs. (3) and (4)
(`integers-2025-A17-thm-1`). -/
public theorem frobeniusPartitionRepCount_four_two_dissection :
    𝔣 1 ^ 12 * 𝔣 4 ^ 4 * 𝔣 5 * 𝔣 10 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n) : ℤ)) =
      𝔣 1 ^ 3 * 𝔣 2 ^ 10 * 𝔣 4 ^ 2 * 𝔣 5 ^ 2 * 𝔣 10 + 2 * X * 𝔣 2 ^ 15 * 𝔣 5 * 𝔣 20 ^ 2
        - 8 * X * 𝔣 1 ^ 5 * 𝔣 4 ^ 10 * 𝔣 10 ^ 3 ∧
    𝔣 1 ^ 6 * 𝔣 4 ^ 2 * 𝔣 5 ^ 2 *
        PowerSeries.mk (fun n => (frobeniusPartitionRepCount 4 (2 * n + 1) : ℤ)) =
      𝔣 2 ^ 7 * 𝔣 10 ^ 2 :=
  FrobeniusPartitionsFourRepetitionsComplete.frob_two_dissection_aux

open scoped Classical in
/-- **A fifth-power Euler product identity with explicit coefficients.** Write
$f_k = \prod_{i \ge 1} (1 - q^{ki})$ for the Euler products, as integer power series in $q$. Then
$f_1^5 = f_2^2 \sum_{n \ge 0} c_n q^n$, where $c_n = 6k + 1$ for a chosen integer $k$ with
$k(3k + 1) = 2n$ when such an integer exists, and $c_n = 0$ otherwise.

Source: derived here; this restates the private lemma `quintuple_product_spec` of this file. -/
public theorem qEulerProduct_one_pow_five_eq_mul_mk :
    𝔣 1 ^ 5 = 𝔣 2 ^ 2 * PowerSeries.mk fun n =>
      if h : ∃ k : ℤ, k * (3 * k + 1) = 2 * (n : ℤ) then 6 * h.choose + 1 else 0 :=
  FrobeniusPartitionsFourRepetitionsComplete.quintuple_product_spec

end

end MetaMathlibExt
