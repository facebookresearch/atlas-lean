/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.LiminfLimsup
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.NumberTheory.LSeries.WeakPNT

/-!
# Maximal order of the number of distinct prime factors

The upper bound compares the logarithms of the prime factors of $n$ to $\log\log n$;
the prime number theorem shows that the positive excess from small primes is negligible.
Primorials attain the limiting ratio.

## References

* A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
  Fall 2005, version 2013.01.07, §3.3, Theorem 3.7(ii), pp. 93–94.
-/

open Filter Finset Real Asymptotics
open scoped Topology

namespace ArithmeticFunction

-- A missing small prime can only increase the right side, and an additional large prime
-- contributes at least log x to the logarithm of n.
private lemma omega_mul_log_le (n : ℕ) (hn : 0 < n) {x : ℝ} (hx : 0 < x) :
    (cardDistinctFactors n : ℝ) * Real.log x ≤
      Real.log n + (⌊x⌋₊.primeCounting * Real.log x - Chebyshev.theta x) := by
  let s := n.primeFactors
  let t := Nat.primesLE ⌊x⌋₊
  let f := fun p : ℕ ↦ Real.log x - Real.log p
  have h₁ : ∑ p ∈ s, f p ≤ ∑ p ∈ s ∩ t, f p := by
    apply sum_le_sum_of_subset_of_nonpos inter_subset_left
    intro p hp hpt
    have hpx : ¬p ≤ ⌊x⌋₊ := fun h ↦ hpt (mem_inter.mpr
      ⟨hp, Nat.mem_primesLE.mpr ⟨h, Nat.prime_of_mem_primeFactors hp⟩⟩)
    exact sub_nonpos.mpr (Real.log_le_log hx (le_of_lt (Nat.lt_of_floor_lt (lt_of_not_ge hpx))))
  have h₂ : ∑ p ∈ s ∩ t, f p ≤ ∑ p ∈ t, f p := by
    apply sum_le_sum_of_subset_of_nonneg inter_subset_right
    intro p hp _
    exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos)
      ((Nat.le_floor_iff hx.le).mp (Nat.mem_primesLE.mp hp).1))
  have hlog : ∑ p ∈ s, Real.log p ≤ Real.log n := by
    have hpos : ∀ p ∈ s, (0 : ℝ) < p := fun p hp ↦ by exact_mod_cast Nat.pos_of_mem_primeFactors hp
    rw [← Real.log_prod (fun p hp ↦ (hpos p hp).ne'), ← Nat.cast_prod]
    exact Real.log_le_log (by exact_mod_cast prod_pos (fun p hp ↦ Nat.pos_of_mem_primeFactors hp))
      (by exact_mod_cast Nat.le_of_dvd hn n.prod_primeFactors_dvd)
  have hθ : ∑ p ∈ t, Real.log p = Chebyshev.theta x := by rw [Chebyshev.theta_eq_sum_primesLE]
  have h := h₁.trans h₂
  simp only [f, sum_sub_distrib, sum_const, nsmul_eq_mul, hθ] at h
  rw [cardDistinctFactors_eq_card_primeFactors, ← Nat.primesLE_card_eq_primeCounting]
  linarith

private noncomputable abbrev ratio (n : ℕ) : ℝ :=
  (cardDistinctFactors n : ℝ) / (Real.log n / Real.log (Real.log n))

private lemma ratio_primorial : Tendsto (fun n ↦ ratio (primorial n)) atTop (𝓝 1) := by
  have hn : Tendsto (fun n : ℕ ↦ (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hπ : (fun n : ℕ ↦ (n.primeCounting : ℝ)) ~[atTop] fun n ↦ (n : ℝ) / Real.log n := by
    simpa [Function.comp_def] using Nat.isEquivalent_primeCounting.comp_tendsto hn
  have hP := Nat.isEquivalent_log_primorial_id
  have he := hπ.div (hP.div (hP.log hn))
  have hden : ∀ᶠ n : ℕ in atTop, ((n : ℝ) / Real.log n) / ((n : ℝ) / Real.log n) = 1 := by
    filter_upwards [eventually_gt_atTop 1] with n hn'
    have : 1 < (n : ℝ) := by exact_mod_cast hn'
    exact div_self (div_ne_zero (by positivity) (Real.log_pos this).ne')
  have he' : (fun n : ℕ ↦ (n.primeCounting : ℝ) /
      (Real.log (primorial n) / Real.log (Real.log (primorial n)))) ~[atTop] (fun _ ↦ (1 : ℝ)) :=
    he.congr_right hden
  simpa only [ratio, cardDistinctFactors_eq_card_primeFactors, primeFactors_primorial,
    Nat.primesLE_card_eq_primeCounting] using he'.symm.tendsto_nhds tendsto_const_nhds

/-- **Maximal order of the number of distinct prime factors.** If $\omega(n)$ counts the
distinct prime divisors of $n$, then the limit superior of $\omega(n)/(\log n/\log\log n)$
as $n$ tends to infinity is $1$. Here $\log$ is the natural logarithm, with $\log 0=0$ and
division by zero set to zero.

Source: A. J. Hildebrand, *Introduction to Analytic Number Theory*, Math 531 lecture notes,
version 2013.01.07, §3.3, Theorem 3.7(ii), pp. 93–94. -/
public theorem limsup_cardDistinctFactors_div_log_div_log_log :
    limsup (fun n : ℕ ↦ (cardDistinctFactors n : ℝ) / (Real.log n / Real.log (Real.log n)))
      atTop = 1 := by
  change limsup ratio atTop = 1
  let E (x : ℝ) := (⌊x⌋₊.primeCounting * Real.log x - Chebyshev.theta x) / x
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hE : Tendsto (fun n : ℕ ↦ 1 + E (Real.log n)) atTop (𝓝 1) := by
    simpa [E, Function.comp_def] using tendsto_const_nhds (x := (1 : ℝ)) |>.add
      (Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero.comp hlog)
  have hub : ∀ᶠ n : ℕ in atTop, ratio n ≤ 1 + E (Real.log n) := by
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h := omega_mul_log_le n (by omega) hl
    dsimp [ratio, E]
    rw [div_div_eq_mul_div, ← div_self hl.ne' (a := Real.log n), ← add_div]
    exact (div_le_div_iff_of_pos_right hl).2 h
  have hbound : atTop.IsBoundedUnder (· ≤ ·) ratio := by
    refine ⟨2, ?_⟩
    change ∀ᶠ n : ℕ in atTop, ratio n ≤ 2
    filter_upwards [hub, hE.eventually_lt_const (by norm_num : (1 : ℝ) < 2)] with n h₁ h₂
    exact h₁.trans h₂.le
  have hL : Tendsto (fun n : ℕ ↦ Real.log (primorial n)) atTop atTop :=
    Nat.isEquivalent_log_primorial_id.symm.tendsto_atTop tendsto_natCast_atTop_atTop
  have hP : Tendsto primorial atTop atTop := tendsto_natCast_atTop_iff.mp <|
    tendsto_atTop_mono (fun n ↦ Real.log_le_self (by positivity)) hL
  refine le_antisymm ?_ ?_
  · rw [← hE.limsup_eq]
    refine limsup_le_limsup hub (isCoboundedUnder_le_of_eventually_le atTop (x := 0) ?_)
      hE.isBoundedUnder_le
    filter_upwards [hlog.eventually_gt_atTop 1] with n hn
    change 1 < Real.log (n : ℝ) at hn
    exact div_nonneg (Nat.cast_nonneg _) (div_nonneg (by linarith) (Real.log_pos hn).le)
  · apply le_of_forall_lt_imp_le_of_dense
    intro c hc
    apply le_limsup_of_frequently_le _ hbound
    exact hP.frequently ((ratio_primorial.eventually_const_lt hc).mono fun _ h ↦ h.le).frequently

end ArithmeticFunction
