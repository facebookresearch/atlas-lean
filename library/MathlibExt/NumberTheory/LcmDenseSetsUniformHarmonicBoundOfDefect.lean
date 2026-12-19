/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Basic
public import MathlibExt.NumberTheory.LcmDenseSets
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.Totient

/-!
# Harmonic sums of sets with small gcd defect

`MetaMathlibExt.uniform_harmonic_bound_of_defect` bounds the harmonic sum uniformly over sets
with bounded gcd defect.
-/

namespace MetaMathlibExt

@[expose] public section

open Filter Finset

section Helpers

open Real

private lemma tendsto_truncLog : Tendsto truncLog atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_left _ _) Real.tendsto_log_atTop

private lemma rpow_tsum_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + (s - 1)⁻¹ := by
  have hneg : -s < -1 := by linarith
  have hmono : AntitoneOn (fun y : ℝ => y ^ (-s)) (Set.Ici 1) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le ha) hab (by linarith)
  have hint := AntitoneOn.tsum_comp_add_le_integral (f := fun y : ℝ => y ^ (-s)) 1
    (by simpa using hmono)
    (by simpa using integrableOn_Ioi_rpow_of_lt hneg zero_lt_one)
    (fun y hy => by
      have hy' : (1 : ℝ) < y := by simpa using hy
      exact Real.rpow_nonneg (zero_le_one.trans hy'.le) _)
  simp only [Nat.cast_one, integral_Ioi_rpow_of_lt hneg zero_lt_one, one_rpow] at hint
  rw [show -s + 1 = -(s - 1) by ring, div_neg, neg_div, neg_neg, one_div] at hint
  rw [← (Real.summable_nat_rpow.mpr hneg).sum_add_tsum_nat_add 2,
    sum_range_succ, sum_range_one]
  simp only [Nat.cast_zero, Real.zero_rpow (show -s ≠ 0 by linarith), Nat.cast_one,
    Real.one_rpow, zero_add]
  exact add_le_add_right hint 1

private noncomputable def primeWeight (s t : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (-s) * t ^ n.primeFactors.card

private lemma primeWeight_nonneg (s : ℝ) {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ primeWeight s t n := by
  unfold primeWeight
  positivity

private lemma primeWeight_summable {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Summable (primeWeight s t) :=
  (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).of_nonneg_of_le
    (primeWeight_nonneg s ht) fun n =>
    mul_le_of_le_one_right (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_le_one₀ ht ht')

private lemma primePowerRatio {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-s) ≤ (p : ℝ)⁻¹ := by
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

private lemma primePowerRatio_lt_one {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (-s) < 1 :=
  (primePowerRatio hs hp).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

private lemma primeWeight_local {s : ℝ} (hs : 1 < s) (t : ℝ) {p : ℕ} (hp : p.Prime) :
    ∑' k : ℕ, primeWeight s t (p ^ k) =
      1 + t * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s))) := by
  let a := (p : ℝ) ^ (-s)
  have ha : ‖a‖ < 1 :=
    (Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans_lt
      (primePowerRatio_lt_one hs hp)
  have he (k : ℕ) : primeWeight s t (p ^ (k + 1)) = a ^ k * (t * a) := by
    unfold primeWeight
    rw [Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp, card_singleton, pow_one,
      Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg p),
      mul_comm ((k + 1 : ℕ) : ℝ), Real.rpow_mul_natCast (Nat.cast_nonneg p)]
    change a ^ (k + 1) * t = _
    rw [pow_succ]
    ring
  have hsum : Summable (fun k : ℕ => primeWeight s t (p ^ k)) := by
    apply (summable_nat_add_iff 1).1
    simpa only [he] using (summable_geometric_of_norm_lt_one ha).mul_right (t * a)
  rw [← hsum.sum_add_tsum_nat_add 1, sum_range_one, pow_zero]
  simp only [he]
  simp only [primeWeight, Nat.cast_one, Real.one_rpow, Nat.primeFactors_one, card_empty, pow_zero,
    mul_one]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one ha]
  ring

private lemma primeWeight_euler {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) (ht' : t ≤ 1) (N : ℕ) :
    ∑' n : N.smoothNumbers, primeWeight s t n =
      ∏ p ∈ N.primesBelow, (1 + t * ((p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)))) := by
  have hm {m n : ℕ} (h : m.Coprime n) :
      primeWeight s t (m * n) = primeWeight s t m * primeWeight s t n := by
    simp only [primeWeight, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _),
      h.primeFactors_mul, card_union_of_disjoint h.disjoint_primeFactors, pow_add]
    ring
  have hnorm : Summable (fun n => ‖primeWeight s t n‖) := by
    simpa only [Real.norm_of_nonneg (primeWeight_nonneg s ht _)] using
      primeWeight_summable hs ht ht'
  rw [← EulerProduct.prod_primesBelow_tsum_eq_tsum_smoothNumbers
    (by simp [primeWeight]) hm hnorm N]
  exact prod_congr rfl fun p hp => primeWeight_local hs t (Nat.prime_of_mem_primesBelow hp)

private lemma recip_le_shifted {x : ℝ} {n : ℕ} (hn : 0 < n) (hnx : (n : ℝ) ≤ x) :
    (n : ℝ)⁻¹ ≤ (3 / 2) * (n : ℝ) ^ (-(1 + (4 * truncLog x)⁻¹)) := by
  have hM := one_le_truncLog x
  have hM' : 0 < 4 * truncLog x := by linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : log (n : ℝ) ≤ truncLog x := (Real.log_le_log hn' hnx).trans (le_max_left _ _)
  have hexp : exp (1 / 4) ≤ 3 / 2 := by
    by_contra! h
    have hpow := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3 / 2) h.le 4
    rw [← Real.exp_nat_mul] at hpow
    norm_num at hpow
    linarith [Real.exp_one_lt_three]
  have hpow : (n : ℝ) ^ (4 * truncLog x)⁻¹ ≤ 3 / 2 := by
    rw [Real.rpow_def_of_pos hn']
    refine (Real.exp_le_exp.mpr ?_).trans hexp
    rw [← div_eq_mul_inv, div_le_iff₀ hM']
    linarith
  rw [← Real.rpow_neg_one, show (-1 : ℝ) = -(1 + (4 * truncLog x)⁻¹) + (4 * truncLog x)⁻¹ by ring,
    Real.rpow_add hn']
  calc
    _ ≤ (n : ℝ) ^ (-(1 + (4 * truncLog x)⁻¹)) * (3 / 2) :=
      mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hn'.le _)
    _ = _ := mul_comm _ _

private lemma primeRecip_sum_le {x : ℝ} (hx : 1 ≤ x) (hlarge : 3 * log 5 ≤ truncLog2 x) :
    ∑ p ∈ (⌊x⌋₊ + 1).primesBelow, ((p : ℝ) - 1)⁻¹ ≤ 4 * truncLog2 x := by
  let N := ⌊x⌋₊ + 1
  let M := truncLog x
  let s := 1 + (4 * M)⁻¹
  let a (p : ℕ) := (p : ℝ) ^ (-s)
  have hM : 1 ≤ M := one_le_truncLog x
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hs : 1 < s := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
  have ha (p : ℕ) : 0 ≤ a p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have ha' (p : ℕ) (hp : p ∈ N.primesBelow) : a p < 1 :=
    primePowerRatio_lt_one hs (Nat.prime_of_mem_primesBelow hp)
  have he := primeWeight_euler hs (t := 1) (by norm_num) le_rfl N
  simp only [primeWeight, one_pow, mul_one, one_mul] at he
  have hsum : Summable (fun n : ℕ => a n) := Real.summable_nat_rpow.mpr (by linarith)
  have hZ : ∏ p ∈ N.primesBelow, (1 + a p / (1 - a p)) ≤ 1 + 4 * M := by
    rw [← he]
    refine (hsum.tsum_subtype_le _ _ ha).trans ?_
    have h := rpow_tsum_le hs
    simpa [a, s] using h
  have hlog : ∑ p ∈ N.primesBelow, a p ≤ log (1 + 4 * M) := by
    have hpos (p : ℕ) (hp : p ∈ N.primesBelow) : 0 < 1 + a p / (1 - a p) :=
      add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg (ha p) (sub_pos.mpr (ha' p hp)).le)
    calc
      _ ≤ ∑ p ∈ N.primesBelow, log (1 + a p / (1 - a p)) := by
        apply sum_le_sum
        intro p hp
        have hd := sub_pos.mpr (ha' p hp)
        have heq : 1 + a p / (1 - a p) = (1 - a p)⁻¹ := by
          field_simp
          ring
        rw [heq, Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos hd]
      _ = log (∏ p ∈ N.primesBelow, (1 + a p / (1 - a p))) :=
        (Real.log_prod fun p hp => (hpos p hp).ne').symm
      _ ≤ _ := Real.log_le_log (prod_pos hpos) hZ
  change ∑ p ∈ N.primesBelow, ((p : ℝ) - 1)⁻¹ ≤ _
  calc
    _ ≤ ∑ p ∈ N.primesBelow, 3 * a p := by
      apply sum_le_sum
      intro p hp
      have hprime := Nat.prime_of_mem_primesBelow hp
      have hp₂ : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hp₀ : (0 : ℝ) < p := by linarith
      have hp₁ : (0 : ℝ) < (p : ℝ) - 1 := by linarith
      have hpN : p ≤ ⌊x⌋₊ := Nat.lt_succ_iff.mp (Nat.lt_of_mem_primesBelow hp)
      have hpx : (p : ℝ) ≤ x := (Nat.cast_le.mpr hpN).trans (Nat.floor_le (by linarith))
      calc
        _ ≤ 2 * (p : ℝ)⁻¹ := by
          field_simp
          linarith
        _ ≤ 3 * a p := by
          linarith [recip_le_shifted hprime.pos hpx]
    _ = 3 * ∑ p ∈ N.primesBelow, a p := (mul_sum ..).symm
    _ ≤ 4 * truncLog2 x := by
      have hlog' : log (1 + 4 * M) ≤ log 5 + truncLog2 x := calc
        log (1 + 4 * M) ≤ log (5 * M) := Real.log_le_log (by positivity) (by linarith)
        _ = log 5 + log M := Real.log_mul (by norm_num) hM₀.ne'
        _ ≤ _ := add_le_add_right (show log M ≤ truncLog2 x from le_max_left _ _) _
      linarith

-- The factor for each prime is at most the exponential of its nonconstant contribution.
private lemma primeWeight_sum_le {s t : ℝ} (hs : 1 < s) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (N : ℕ) (B : Finset ℕ) (hB : ∀ n ∈ B, 0 < n ∧ n < N) :
    ∑ n ∈ B, primeWeight s t n ≤
      exp (t * ∑ p ∈ N.primesBelow, ((p : ℝ) - 1)⁻¹) := by
  rw [mul_sum, Real.exp_sum]
  calc
    _ ≤ ∑' n : N.smoothNumbers, primeWeight s t n := by
      rw [_root_.tsum_subtype]
      have hmem (n : ℕ) (hn : n ∈ B) : n ∈ N.smoothNumbers :=
        Nat.mem_smoothNumbers.mpr ⟨(hB n hn).1.ne', fun p hp =>
          (Nat.le_of_mem_primeFactorsList hp).trans_lt (hB n hn).2⟩
      refine le_trans ?_ (((primeWeight_summable hs ht ht').indicator _).sum_le_tsum B
        (fun n _ => Set.indicator_nonneg (fun n _ => primeWeight_nonneg s ht n) _))
      exact (sum_congr rfl fun n hn => (Set.indicator_of_mem (hmem n hn) _).symm).le
    _ ≤ _ := by
      rw [primeWeight_euler hs ht ht' N]
      refine prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
      · have hprime := Nat.prime_of_mem_primesBelow hp
        have ha := sub_pos.mpr (primePowerRatio_lt_one hs hprime)
        positivity
      · have hprime := Nat.prime_of_mem_primesBelow hp
        have hp₁ : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
        have ha := sub_pos.mpr (primePowerRatio_lt_one hs hprime)
        have h : (p : ℝ) ^ (-s) / (1 - (p : ℝ) ^ (-s)) ≤ ((p : ℝ) - 1)⁻¹ := by
          rw [← one_div, div_le_div_iff₀ ha (sub_pos.mpr hp₁)]
          have hb : (p : ℝ) ^ (-s) * p ≤ 1 := by
            apply (le_div_iff₀ (zero_lt_one.trans hp₁)).mp
            simpa only [one_div] using primePowerRatio hs hprime
          linarith
        refine (add_le_add_right (mul_le_mul_of_nonneg_left h ht) 1).trans ?_
        rw [add_comm 1]
        exact Real.add_one_le_exp _


private lemma mem_cutoff {A : Set ℕ} {x : ℝ} {n : ℕ} :
    n ∈ naturalsInSetUpTo A x ↔ 0 < n ∧ n ≤ ⌊x⌋₊ ∧ n ∈ A := by
  classical
  simp [naturalsInSetUpTo, Nat.succ_le_iff, and_assoc]

-- Euler's totient identity gives a lower bound using only the divisor 1 and common primes.
private lemma commonPrime_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {n m : ℕ} (hn : 0 < n) :
    (∑ p ∈ P, if p ∈ n.primeFactors ∧ p ∈ m.primeFactors then (p : ℝ) - 1 else 0)
      ≤ (n.gcd m : ℝ) - 1 := by
  let Q := P.filter (fun p => p ∈ n.primeFactors ∧ p ∈ m.primeFactors)
  have h₁ : 1 ∉ Q := fun h => Nat.not_prime_one (hP _ (mem_filter.mp h).1)
  have hg : n.gcd m ≠ 0 := (Nat.gcd_pos_of_pos_left _ hn).ne'
  have hsub : insert 1 Q ⊆ (n.gcd m).divisors := by
    intro p hp
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hg⟩
    rcases mem_insert.mp hp with rfl | hp
    · exact one_dvd _
    · obtain ⟨_, hpn, hpm⟩ := mem_filter.mp hp
      exact Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hpn) (Nat.dvd_of_mem_primeFactors hpm)
  have h := sum_le_sum_of_subset_of_nonneg
    (f := fun p => (p.totient : ℝ)) hsub (by intros; positivity)
  have hg' : ∑ p ∈ (n.gcd m).divisors, (p.totient : ℝ) = (n.gcd m : ℝ) := by
    exact_mod_cast Nat.sum_totient (n.gcd m)
  rw [hg', sum_insert h₁, Nat.totient_one, Nat.cast_one] at h
  rw [← sum_filter]
  change ∑ p ∈ Q, ((p : ℝ) - 1) ≤ _
  have he : ∑ p ∈ Q, ((p : ℝ) - 1) = ∑ p ∈ Q, (p.totient : ℝ) := by
    refine sum_congr rfl fun p hp => ?_
    have hprime := hP p (mem_filter.mp hp).1
    rw [Nat.totient_prime hprime, Nat.cast_sub hprime.one_le, Nat.cast_one]
  rw [he]
  linarith

private lemma mean_primeFactors_le {C x : ℝ} (hC : 0 < C) {A : Set ℕ}
    (hS : 0 < recipSumUpTo A x) (hdef : lcmDefect A x ≤ C ^ 2)
    (hprime : ∑ p ∈ (⌊x⌋₊ + 1).primesBelow, ((p : ℝ) - 1)⁻¹ ≤ 4 * truncLog2 x) :
    ∑ n ∈ naturalsInSetUpTo A x, ((1 / (n : ℝ)) / recipSumUpTo A x) * n.primeFactors.card
      ≤ 2 * C * √(truncLog2 x) := by
  let B := naturalsInSetUpTo A x
  let P := (⌊x⌋₊ + 1).primesBelow
  let w (n : ℕ) := (1 / (n : ℝ)) / recipSumUpTo A x
  let v (n p : ℕ) := if p ∈ n.primeFactors then w n else 0
  let q (p : ℕ) := ∑ n ∈ B, v n p
  have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hw₁ : ∑ n ∈ B, w n = 1 := by
    simp only [w, ← sum_div]
    exact div_self hS.ne'
  have hq : ∑ p ∈ P, q p =
      ∑ n ∈ B, w n * n.primeFactors.card := by
    rw [show ∑ p ∈ P, q p = ∑ p ∈ P, ∑ n ∈ B, v n p from rfl, sum_comm]
    refine sum_congr rfl fun n hn => ?_
    have hfilter : P.filter (· ∈ n.primeFactors) = n.primeFactors := by
      ext p
      simp only [mem_filter, and_iff_right_iff_imp]
      intro hp
      exact Nat.mem_primesBelow.mpr ⟨(Nat.le_of_mem_primeFactors hp).trans_lt
        (Nat.lt_succ_of_le (mem_cutoff.mp hn).2.1), Nat.prime_of_mem_primeFactors hp⟩
    simp only [v]
    rw [← sum_filter, hfilter]
    simp [mul_comm]
  have hpair (n : ℕ) (hn : n ∈ B) (m : ℕ) :
      ∑ p ∈ P, ((p : ℝ) - 1) * (v n p * v m p) ≤
        ((n.gcd m : ℝ) - 1) * (w n * w m) := by
    have h := commonPrime_sum_le P (fun _ => Nat.prime_of_mem_primesBelow)
      (m := m) (mem_cutoff.mp hn).1
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h (mul_nonneg (hw n) (hw m)))
    rw [sum_mul]
    apply sum_le_sum
    intro p _
    by_cases hp : p ∈ n.primeFactors <;> by_cases hp' : p ∈ m.primeFactors <;>
      simp [v, hp, hp', -Nat.mem_primeFactors]
  have hmom :
      ∑ n ∈ B, ∑ m ∈ B, ((n.gcd m : ℝ) - 1) * (w n * w m) = lcmDefect A x := by
    simp_rw [sub_mul, one_mul, sum_sub_distrib, ← mul_sum, hw₁, mul_one]
    rw [lcmDefect, hw₁]
    congr 1
    unfold gcdLogarithmicMoment
    rw [sum_div]
    apply sum_congr rfl
    intro n _
    rw [sum_div]
    apply sum_congr rfl
    intro m _
    simp only [w, div_eq_mul_inv, one_mul, mul_inv_rev, pow_two]
    ring
  have henergy : ∑ p ∈ P, ((p : ℝ) - 1) * q p ^ 2 ≤ C ^ 2 := by
    have heq : ∑ p ∈ P, ((p : ℝ) - 1) * q p ^ 2 =
        ∑ n ∈ B, ∑ m ∈ B, ∑ p ∈ P, ((p : ℝ) - 1) * (v n p * v m p) := by
      simp only [q, pow_two]
      simp_rw [sum_mul_sum, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    rw [heq]
    rw [← hmom] at hdef
    exact (sum_le_sum fun n hn => sum_le_sum fun m _ => hpair n hn m).trans hdef
  have hp₁ (p : ℕ) (hp : p ∈ P) : (1 : ℝ) < p := by
    exact_mod_cast (Nat.prime_of_mem_primesBelow hp).one_lt
  have hcs := sum_sq_le_sum_mul_sum_of_sq_le_mul P (r := q)
    (f := fun p => ((p : ℝ) - 1) * q p ^ 2) (g := fun p => ((p : ℝ) - 1)⁻¹)
    (fun p hp => mul_nonneg (sub_nonneg.mpr (hp₁ p hp).le) (sq_nonneg _))
    (fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (hp₁ p hp).le))
    (fun p hp => by field_simp [ne_of_gt (sub_pos.mpr (hp₁ p hp))]; rfl)
  have hsq : (∑ p ∈ P, q p) ^ 2 ≤ (2 * C * √(truncLog2 x)) ^ 2 := by
    refine hcs.trans ?_
    have h := mul_le_mul henergy hprime
      (sum_nonneg fun p hp => inv_nonneg.mpr (sub_nonneg.mpr (hp₁ p hp).le)) (sq_nonneg C)
    calc
      _ ≤ C ^ 2 * (4 * truncLog2 x) := h
      _ = _ := by
        rw [mul_pow, Real.sq_sqrt (show 0 ≤ truncLog2 x from zero_le_one.trans (one_le_truncLog _))]
        ring
  rw [hq] at hsq
  exact le_of_sq_le_sq hsq (by positivity)

end Helpers

/-- **Harmonic sums of sets with small gcd defect.** For a set $A$ of natural numbers and a real
number $x$, let $S_A(x)$ be the sum of $1/n$ over $n \in A$ with $1 \le n \le x$, and let the
defect of $A$ at $x$ be the sum of $\gcd(n, m)/(nm)$ over $n, m \in A$ with $1 \le n, m \le x$,
divided by $S_A(x)^2$, minus $1$ (the defect is $-1$ when $S_A(x) = 0$). Let
$\operatorname{Log} x = \max(\log x, 1)$ be the truncated logarithm, let
$\operatorname{Log}_2 x = \operatorname{Log}(\operatorname{Log} x)$ and let
$\operatorname{Log}_3 x = \operatorname{Log}(\operatorname{Log}_2 x)$. For every real
$C_0 > 0$ there are a function $e : \mathbb{R} \to \mathbb{R}$ with $e(x) \to 0$ as
$x \to \infty$ and a real $x_0$ such that for every real $x \ge x_0$ and every set $A$ of natural
numbers whose defect at $x$ is at most $C_0^2$,
$$S_A(x) \le \exp\bigl((C_0 + e(x)) (\operatorname{Log}_2 x)^{1/2} \operatorname{Log}_3 x\bigr).$$

The function $e$ and the threshold $x_0$ are chosen before $x$ and $A$, so the $o(1)$ error is
uniform in $A$.

Source: Terence Tao, *Dense Sets of Natural Numbers with Unusually Large Least Common Multiples*,
INTEGERS 24 (2024), Article A100, Theorem 2(ii).
-/
public theorem uniform_harmonic_bound_of_defect :
    ∀ C₀ : ℝ, 0 < C₀ →
      ∃ e : ℝ → ℝ,
        Tendsto e atTop (nhds 0) ∧
        ∀ᶠ x in atTop,
          ∀ A : Set ℕ,
            lcmDefect A x ≤ C₀ ^ 2 →
            recipSumUpTo A x ≤
              Real.exp ((C₀ + e x) *
                truncLog2 x ^ (1 / 2 : ℝ) * truncLog3 x)
    := by
  classical
  intro C₀ hC
  have hL : Tendsto truncLog2 atTop atTop := tendsto_truncLog.comp tendsto_truncLog
  have hT : Tendsto truncLog3 atTop atTop := tendsto_truncLog.comp hL
  refine ⟨fun x => 5 / truncLog3 x, ?_, ?_⟩
  · simpa using (tendsto_const_nhds (x := (5 : ℝ))).div_atTop hT
  filter_upwards [eventually_ge_atTop (1 : ℝ), hL.eventually_ge_atTop (3 * Real.log 5)]
    with x hx hlarge
  intro A hdef
  let B := naturalsInSetUpTo A x
  let S := recipSumUpTo A x
  let L := truncLog2 x
  let R := Real.sqrt L
  let t := R⁻¹
  let s := 1 + (4 * truncLog x)⁻¹
  have hL₁ : 1 ≤ L := one_le_truncLog _
  have hR₁ : 1 ≤ R := by
    simpa [R] using Real.sqrt_le_sqrt hL₁
  have hR : 0 < R := zero_lt_one.trans_le hR₁
  have hT₁ : 1 ≤ truncLog3 x := one_le_truncLog _
  have hT₀ : 0 < truncLog3 x := zero_lt_one.trans_le hT₁
  have ht : 0 ≤ t := inv_nonneg.mpr hR.le
  have ht' : t ≤ 1 := inv_le_one_of_one_le₀ hR₁
  have hM : 1 ≤ truncLog x := one_le_truncLog x
  have hs : 1 < s := lt_add_of_pos_right _ (inv_pos.mpr (by positivity))
  change S ≤ Real.exp ((C₀ + 5 / truncLog3 x) * L ^ (1 / 2 : ℝ) * truncLog3 x)
  rw [← Real.sqrt_eq_rpow]
  change S ≤ Real.exp ((C₀ + 5 / truncLog3 x) * R * truncLog3 x)
  by_cases hS : 0 < S
  · let w (n : ℕ) := (1 / (n : ℝ)) / S
    let a := Real.log R
    let μ := ∑ n ∈ B, w n * (n.primeFactors.card : ℝ)
    have hw (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
    have hw₁ : ∑ n ∈ B, w n = 1 := by
      simp only [w, ← sum_div]
      exact div_self hS.ne'
    have ha : 0 ≤ a := Real.log_nonneg hR₁
    have hprime := primeRecip_sum_le hx hlarge
    have hmean : μ ≤ 2 * C₀ * R := mean_primeFactors_le hC hS hdef hprime
    have hweight (n : ℕ) : Real.exp (-a * (n.primeFactors.card : ℝ)) =
        t ^ n.primeFactors.card := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_neg, Real.exp_log hR]
    have hj := convexOn_exp.map_sum_le (t := B) (w := w)
      (p := fun n => -a * (n.primeFactors.card : ℝ))
      (fun n _ => hw n) hw₁ (fun _ _ => Set.mem_univ _)
    have hj' : Real.exp (-a * μ) ≤ ∑ n ∈ B, w n * t ^ n.primeFactors.card := by
      have he : (∑ n ∈ B, w n • (-a * (n.primeFactors.card : ℝ))) = -a * μ := by
        rw [mul_sum]
        exact sum_congr rfl fun n _ => by simp only [smul_eq_mul]; ring
      rw [he] at hj
      simpa only [hweight, smul_eq_mul] using hj
    have hweighted :
        S * Real.exp (-a * μ) ≤ (3 / 2) * Real.exp (4 * R) := by
      calc
        _ ≤ ∑ n ∈ B, (1 / (n : ℝ)) * t ^ n.primeFactors.card := by
          convert mul_le_mul_of_nonneg_left hj' hS.le using 1
          rw [mul_sum]
          exact sum_congr rfl fun n _ => by dsimp [w]; field_simp
        _ ≤ (3 / 2) * ∑ n ∈ B, primeWeight s t n := by
          rw [mul_sum]
          refine sum_le_sum fun n hn => ?_
          obtain ⟨hn₀, hnN, _⟩ := mem_cutoff.mp hn
          have hnx : (n : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans (Nat.floor_le (by linarith))
          rw [primeWeight, ← mul_assoc, one_div]
          exact mul_le_mul_of_nonneg_right (recip_le_shifted hn₀ hnx) (pow_nonneg ht _)
        _ ≤ _ := by
          gcongr
          refine (primeWeight_sum_le hs ht ht' (⌊x⌋₊ + 1) B (fun n hn => ?_)).trans ?_
          · exact ⟨(mem_cutoff.mp hn).1, Nat.lt_succ_of_le (mem_cutoff.mp hn).2.1⟩
          · apply Real.exp_le_exp.mpr
            have hsq : R ^ 2 = L := Real.sq_sqrt (zero_le_one.trans hL₁)
            calc
              _ ≤ t * (4 * L) := mul_le_mul_of_nonneg_left hprime ht
              _ = 4 * R := by rw [← hsq]; dsimp [t]; field_simp
    have hpenalty : a * μ ≤ C₀ * R * truncLog3 x := by
      have ha' : 2 * a ≤ truncLog3 x := by
        rw [show a = Real.log L / 2 from Real.log_sqrt (zero_le_one.trans hL₁)]
        have := le_max_left (Real.log L) (1 : ℝ)
        change _ ≤ truncLog3 x at this
        linarith
      calc
        _ ≤ a * (2 * C₀ * R) := mul_le_mul_of_nonneg_left hmean ha
        _ = (C₀ * R) * (2 * a) := by ring
        _ ≤ (C₀ * R) * truncLog3 x := mul_le_mul_of_nonneg_left ha' (by positivity)
    have hconst : (3 / 2 : ℝ) ≤ Real.exp R := by
      linarith [Real.add_one_le_exp R]
    calc
      S = (S * Real.exp (-a * μ)) * Real.exp (a * μ) := by
        rw [mul_assoc, ← Real.exp_add, show -a * μ + a * μ = 0 by ring, Real.exp_zero, mul_one]
      _ ≤ (Real.exp R * Real.exp (4 * R)) * Real.exp (C₀ * R * truncLog3 x) := by
        exact mul_le_mul (hweighted.trans (mul_le_mul_of_nonneg_right hconst (by positivity)))
          (Real.exp_le_exp.mpr hpenalty) (Real.exp_nonneg _) (by positivity)
      _ = _ := by
        rw [← Real.exp_add, ← Real.exp_add]
        congr 1
        field_simp
        ring
  · exact (le_of_not_gt hS).trans (Real.exp_nonneg _)

end

end MetaMathlibExt
