/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CrootUnitFractions.PrimeIntervalMass
import MathlibExt.NumberTheory.ErdosKacTruncation

/-!
# Prime reciprocal mass shared by distinct window integers

A prime dividing two integers divides their difference. Splitting the factors of a nonzero
difference at the logarithm of the scale gives a uniform small-overlap estimate.
-/

open Filter Finset Real Topology

namespace MathlibExt.NumberTheory.CrootUnitFractions

/-- Elements of the finite prime support `Q` that divide the integer `w`. In particular the
support at zero is all of `Q`. -/
@[expose] public def primeSupportAt (Q : Finset ℕ) (w : ℤ) : Finset ℕ :=
  Q.filter (fun p : ℕ ↦ (p : ℤ) ∣ w)

private theorem primeFactors_card_mul_log_two {n B : ℕ} (hn : 0 < n) (hle : n ≤ B ^ 105) :
    n.primeFactors.card * log 2 ≤ 105 * log B := by
  have ht := Nat.threshold_pow_card_large_primeFactors hn (T := 2) (by norm_num)
  rw [filter_true_of_mem (fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)]
    at ht
  have hlog := log_le_log (show (0 : ℝ) < 2 ^ n.primeFactors.card by positivity)
    (ht.trans (Nat.cast_le.mpr hle))
  simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using hlog

private theorem primeFactors_mass_split {B n : ℕ} (hB : 1 < B) (hn : 0 < n) (hle : n ≤ B ^ 105) :
    (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) ≤
      (∑ p ∈ Nat.primesLE ⌊log B⌋₊, (p : ℝ)⁻¹) + 105 / log 2 := by
  have hlog : 0 < log (B : ℝ) := log_pos (by exact_mod_cast hB)
  have htwo : 0 < log 2 := log_pos (by norm_num)
  let t := ⌊log B⌋₊
  rw [← sum_filter_add_sum_filter_not n.primeFactors (· ≤ t)]
  apply add_le_add
  · apply sum_le_sum_of_subset_of_nonneg _ (fun p _ _ ↦ by positivity)
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2, Nat.prime_of_mem_primeFactors
      (mem_filter.mp hp).1⟩
  · let S := n.primeFactors.filter (fun p ↦ ¬p ≤ t)
    have hp (p : ℕ) (hp : p ∈ S) : (p : ℝ)⁻¹ ≤ (log B)⁻¹ :=
      (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos)
        hlog).mpr (Nat.lt_of_floor_lt (lt_of_not_ge (mem_filter.mp hp).2)).le
    have hs := S.sum_le_card_nsmul _ _ hp
    rw [nsmul_eq_mul, ← div_eq_mul_inv] at hs
    refine hs.trans ((div_le_div_iff₀ hlog htwo).mpr ?_)
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_filter_le ..)) htwo.le).trans
      (primeFactors_card_mul_log_two hn hle)

open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto in
/-- For every `ε > 0`, uniformly for positive integers `n ≤ B^105`, the reciprocal sum of
the distinct prime divisors of `n` is less than `ε * log log B` for sufficiently large `B`. -/
public theorem eventually_primeFactors_mass_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ B : ℕ in atTop,
    ∀ n : ℕ, 0 < n → n ≤ B ^ 105 → (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) < ε * log (log B) := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  let T (B : ℕ) := ⌊log B⌋₊
  have hlog : Tendsto (fun B : ℕ ↦ log B) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hT : Tendsto T atTop atTop := tendsto_nat_floor_atTop.comp hlog
  have hL := tendsto_log_atTop.comp hlog
  have he : 0 < ε / 2 := by positivity
  filter_upwards [eventually_gt_atTop 1, hT.eventually_gt_atTop 1,
    hT.eventually (hC.eventually_lt_const (show C < C + 1 by linarith)),
    hL.eventually (isLittleO_log_id_atTop.bound he), hL.eventually_gt_atTop 0,
    hL.eventually_gt_atTop ((C + 1 + 105 / log 2) / (ε / 2))] with B hB hBT hsum hlin hpos hlarge
  intro n hn hle
  have hT' : (1 : ℝ) < T B := by exact_mod_cast hBT
  have hlogT : log (log (T B)) ≤ log (log (log B)) :=
    log_le_log (log_pos hT') (log_le_log (by positivity) (Nat.floor_le
      (log_nonneg (by exact_mod_cast hB.le))))
  change 0 < log (log (B : ℝ)) at hpos
  have hlimit : log (log (log B)) ≤ ε / 2 * log (log B) := by
    simp only [Function.comp_apply, id_eq, norm_eq_abs, abs_of_pos hpos] at hlin
    exact (le_abs_self _).trans hlin
  have hconst := (div_lt_iff₀ he).mp hlarge
  have hsplit := primeFactors_mass_split hB hn hle
  simp only [one_div] at hsum
  change (∑ p ∈ (T B).primesLE, (p : ℝ)⁻¹) - log (log (T B)) < C + 1 at hsum
  change _ < ε * log (log (B : ℝ))
  change (∑ p ∈ n.primeFactors, (p : ℝ)⁻¹) ≤
    (∑ p ∈ (T B).primesLE, (p : ℝ)⁻¹) + 105 / log 2 at hsplit
  dsimp only [Function.comp_apply] at hconst
  linarith

/-- For every `ε > 0`, uniformly in the finite set of primes `Q`, distinct integers at distance
at most `B^105` share less than `ε * log log B` in reciprocal prime mass from `Q` for all
sufficiently large `B`. -/
public theorem eventually_window_overlap_lt {ε : ℝ} (hε : 0 < ε) : ∀ᶠ B : ℕ in atTop,
    ∀ (Q : Finset ℕ) (w x : ℤ), (∀ p ∈ Q, p.Prime) → w ≠ x → (w - x).natAbs ≤ B ^ 105 →
      (∑ p ∈ primeSupportAt Q w ∩ primeSupportAt Q x, (p : ℝ)⁻¹) < ε * log (log B) := by
  filter_upwards [eventually_primeFactors_mass_lt hε] with B hB
  intro Q w x hQ hne hdiam
  have hn := Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr hne)
  apply lt_of_le_of_lt _ (hB (w - x).natAbs (Nat.pos_of_ne_zero hn) hdiam)
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _ ↦ by positivity)
  intro p hp
  obtain ⟨ha, hb⟩ := mem_inter.mp hp
  obtain ⟨hq, h₁⟩ := mem_filter.mp ha
  have h₂ := (mem_filter.mp hb).2
  have hdiv : p ∣ (w - x).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (dvd_sub h₁ h₂)
  exact Nat.mem_primeFactors.mpr ⟨hQ _ hq, hdiv, hn⟩

open MetaMathlibExt.calzado_sum_inv_totient_fifth_to_half_tendsto in
/-- For fixed positive integer `r` and `ε > 0`, the reciprocal prime mass up to `B^r` is
less than `(1+ε) * log log B` for all sufficiently large natural `B`. -/
public theorem eventually_total_prime_mass_lt {r : ℕ} (hr : 0 < r) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ B : ℕ in atTop, (∑ p ∈ (B ^ r).primesLE, (p : ℝ)⁻¹) < (1 + ε) * log (log B) := by
  obtain ⟨C, hC⟩ := exists_tendsto_sum_prime_recip_sub_loglog
  have hL : Tendsto (fun B : ℕ ↦ log (log B)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_gt_atTop 1, (tendsto_pow_atTop (α := ℕ) hr.ne').eventually
    (hC.eventually_lt_const (show C < C + 1 by linarith)),
    hL.eventually_gt_atTop ((C + 1 + log r) / ε)] with B hB hm hlarge
  have hlog : 0 < log (B : ℝ) := log_pos (by exact_mod_cast hB)
  simp only [Nat.cast_pow, log_pow, log_mul (Nat.cast_ne_zero.mpr hr.ne') hlog.ne', one_div] at hm
  have hconst := (div_lt_iff₀ hε).mp hlarge
  linarith

end MathlibExt.NumberTheory.CrootUnitFractions
