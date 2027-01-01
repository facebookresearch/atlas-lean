/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.OneModDivisorDensity.Periodic
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity

/-!
# An elementary upper bound for one-modulus divisor density

Summing the densities of multiples of the individual divisors gives a harmonic upper bound.
-/

namespace MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted

open Finset Filter
open scoped Topology

private theorem exists_progression_index {m d : ℕ} {X : ℝ} (hm : 0 < m) (hd : 1 < d)
    (hc : d ≡ 1 [MOD m]) (hX : (d : ℝ) < X) :
    ∃ k ∈ Icc 1 ⌊X⌋₊, d = m * k + 1 := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hd.le).mp hc.symm
  have hk' : m * k + 1 = d := by omega
  refine ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, hk'.symm⟩
  · by_contra! hz
    simp [show k = 0 by omega] at hk'
    omega
  · exact (Nat.le_mul_of_pos_left k hm).trans ((by omega : m * k ≤ d).trans (Nat.le_floor hX.le))

private theorem card_dvd_in_period {d L : ℕ} (hd : 0 < d) (hdL : d ∣ L) :
    ((range L).filter (d ∣ ·)).card = L / d := by
  simpa [Nat.count_eq_card_filter_range, Nat.modEq_zero_iff_dvd, Nat.mod_eq_zero_of_dvd hdL] using
    Nat.count_modEq_card L hd 0

private theorem density_le_sum {m : ℕ} (hm : 0 < m) (α : ℝ) :
    let T := ⌊Real.exp ((m : ℝ) ^ α)⌋₊
    oneModDensity m α ≤ ∑ k ∈ Icc 1 T, ((m * k + 1 : ℕ) : ℝ)⁻¹ := by
  classical
  intro T
  let s := Icc 1 T
  let L := s.lcm (fun k ↦ m * k + 1)
  have hL : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by simp))
  have hcommon (k : ℕ) (hk : k ∈ s) : m * k + 1 ∣ L := dvd_lcm hk
  rw [oneModDensity_eq_period hL (fun d hc hd hX ↦ by
    obtain ⟨k, hk, rfl⟩ := exists_progression_index hm hd hc hX
    exact hcommon k hk)]
  let b (k : ℕ) := (range L).filter (m * k + 1 ∣ ·)
  have hsub : oneModDivisible m α ∩ Set.Iio L ⊆ (↑(s.biUnion b) : Set ℕ) := by
    rintro n ⟨⟨d, hc, hd, hX, hdvd⟩, hn⟩
    obtain ⟨k, hk, rfl⟩ := exists_progression_index hm hd hc hX
    exact mem_biUnion.mpr ⟨k, hk, mem_filter.mpr ⟨mem_range.mpr hn, hdvd⟩⟩
  have hcard : (oneModDivisible m α ∩ Set.Iio L).ncard ≤ ∑ k ∈ s, (b k).card := by
    apply le_trans _ card_biUnion_le
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub (s.biUnion b).finite_toSet
  change _ ≤ ∑ k ∈ s, _
  apply (div_le_iff₀ (Nat.cast_pos.mpr hL)).2
  rw [sum_mul]
  calc
    _ ≤ ((∑ k ∈ s, (b k).card : ℕ) : ℝ) := Nat.cast_le.mpr hcard
    _ = _ := by
      push_cast only [Nat.cast_sum]
      apply sum_congr rfl
      intro k hk
      dsimp only [b]
      rw [card_dvd_in_period (Nat.succ_pos _) (hcommon k hk), Nat.cast_div (hcommon k hk)
        (by positivity)]
      exact div_eq_inv_mul _ _

/-- **Harmonic bound for divisors congruent to one.** For any positive integer $m$ and real
$\alpha$, the density is at most $(1+m^\alpha)/m$. -/
public theorem oneModDensity_le_harmonic_bound {m : ℕ} (hm : 0 < m) (α : ℝ) :
    oneModDensity m α ≤ (1 + (m : ℝ) ^ α) / m := by
  let X := Real.exp ((m : ℝ) ^ α)
  have hX : 1 ≤ X := Real.one_le_exp (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  apply (density_le_sum hm α).trans
  calc
    _ ≤ ∑ k ∈ Icc 1 ⌊X⌋₊, (k : ℝ)⁻¹ / m := by
      apply sum_le_sum
      intro k hk
      have hk' : 0 < (k : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hk).1
      rw [Nat.cast_add_one, Nat.cast_mul, div_eq_mul_inv, ← mul_inv_rev]
      exact inv_anti₀ (mul_pos (Nat.cast_pos.mpr hm) hk') (by linarith)
    _ = (harmonic ⌊X⌋₊ : ℝ) / m := by
      rw [← sum_div, harmonic_eq_sum_Icc]
      push_cast
      rfl
    _ ≤ (1 + (m : ℝ) ^ α) / m := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      simpa [X] using harmonic_floor_le_one_add_log X hX

/-- **Vanishing below exponent one.** For every real $\alpha<1$, the density of integers
admitting a divisor $d\equiv 1\pmod m$ with $1<d<\exp(m^\alpha)$ tends to zero as $m\to\infty$. -/
public theorem tendsto_oneModDensity_zero_of_lt_one {α : ℝ} (hα : α < 1) :
    Tendsto (fun m : ℕ ↦ oneModDensity m α) atTop (𝓝 0) := by
  have hpow := (tendsto_rpow_neg_atTop (sub_pos.mpr hα)).comp tendsto_natCast_atTop_atTop
  have hlim := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).add hpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [zero_add, Function.comp_apply] using hlim) ?_ ?_
  · filter_upwards with m
    let L := (⌊Real.exp ((m : ℝ) ^ α)⌋₊).factorial
    have hcommon (d : ℕ) (_hc : d ≡ 1 [MOD m]) (hd : 1 < d) (hX : (d : ℝ) < _) : d ∣ L :=
      Nat.dvd_factorial (by omega) (Nat.le_floor hX.le)
    rw [oneModDensity_eq_period (Nat.factorial_pos _) hcommon]
    positivity
  · filter_upwards [eventually_gt_atTop (0 : ℕ)] with m hm
    apply (oneModDensity_le_harmonic_bound hm α).trans_eq
    rw [add_div, neg_sub, Real.rpow_sub_one (Nat.cast_ne_zero.mpr hm.ne')]

/-- **Empty divisor set for nonpositive exponents.** When $m\ge 2$ and $\alpha\le 0$, no
integer $d\equiv 1\pmod m$ satisfies $1<d<\exp(m^\alpha)$. -/
public theorem oneModDivisible_eq_empty_of_nonpos {m : ℕ} (hm : 2 ≤ m) {α : ℝ} (hα : α ≤ 0) :
    oneModDivisible m α = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro n ⟨d, hc, hd, hX, _⟩
  have hpow := Real.rpow_le_one_of_one_le_of_nonpos (x := (m : ℝ))
    (by exact_mod_cast (show 1 ≤ m by omega)) hα
  have hlt : (d : ℝ) < 3 := (hX.trans_le (Real.exp_le_exp.mpr hpow)).trans
    (by linarith [Real.exp_one_lt_d9])
  have hd3 : d < 3 := by exact_mod_cast hlt
  have he : d = 2 := by omega
  have hdiv := (Nat.modEq_iff_dvd' hd.le).mp hc.symm
  rw [he] at hdiv
  have : m = 1 := Nat.dvd_one.mp hdiv
  omega

end MathlibExt.NumberTheory.OneModDivisorDensityErdosProblem697Wanted
