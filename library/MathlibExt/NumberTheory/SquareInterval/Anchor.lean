/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SquareInterval.Defs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Log
import MathlibExt.NumberTheory.PrimeCounting.ExplicitPrimeEstimates

/-!
# The finite anchor for the sieve density

At the cutoff 65536, bound the density and logarithmic mass by fixed-point natural
numbers. Each prime updates the density bounds by directed rounding. The mass
bounds come from the binary logarithm of the 128th power of each prime.
-/

namespace Nat.SquareInterval

open MetaMathlibExt.ExplicitPrimeEstimates (primeFlag primeFlag_eq)

private def scale : ℕ := 100000000000

private noncomputable def scaled (n : ℕ) : ℝ := (n : ℝ) / (scale : ℝ)

private theorem scaled_nonneg (n : ℕ) : 0 ≤ scaled n := by
  unfold scaled
  positivity

private theorem scaled_self : scaled scale = 1 := by norm_num [scaled, scale]

private theorem scaled_add (a b : ℕ) : scaled (a + b) = scaled a + scaled b := by
  simp only [scaled, Nat.cast_add, add_div]

private theorem scaled_mul (a b : ℕ) : scaled (a * b) = scaled a * (b : ℝ) := by
  simp only [scaled, Nat.cast_mul]
  ring

private theorem scaled_floor_le (n d : ℕ) : scaled (n / d) ≤ scaled n / (d : ℝ) := by
  simp only [scaled, div_right_comm (n : ℝ)]
  exact div_le_div_of_nonneg_right Nat.cast_div_le (Nat.cast_nonneg _)

private theorem le_scaled_of_le_mul {n d q : ℕ} (hd : 0 < d) (h : n ≤ q * d) :
    scaled n / (d : ℝ) ≤ scaled q := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr hd), ← scaled_mul]
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (Nat.cast_nonneg _)

private theorem lt_succ_div_mul (n : ℕ) {d : ℕ} (hd : 0 < d) :
    n < (n / d + 1) * d :=
  (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self _)

private theorem le_scaled_ceil (n : ℕ) {d : ℕ} (hd : 0 < d) :
    scaled n / (d : ℝ) ≤ scaled ((n + (d - 1)) / d) := by
  apply le_scaled_of_le_mul hd
  have h := lt_succ_div_mul (n + (d - 1)) hd
  rw [Nat.add_mul, Nat.one_mul] at h
  omega

private def logBits (p : ℕ) : ℕ := Nat.log2 (p ^ 128)

private theorem log_bounds {p : ℕ} (hp : 2 ≤ p) :
    (69314 : ℝ) * (logBits p : ℝ) ≤ 12800000 * Real.log p ∧
    12800000 * Real.log p ≤ (69315 : ℝ) * ((logBits p : ℝ) + 1) := by
  have hp0 : p ≠ 0 := by omega
  have h₁ : (2 : ℝ) ^ logBits p ≤ (p : ℝ) ^ (128 : ℕ) := by
    exact_mod_cast (show 2 ^ logBits p ≤ p ^ 128 by
      rw [logBits, Nat.log2_eq_log_two]
      exact Nat.pow_log_le_self _ (pow_ne_zero _ hp0))
  have h₂ : (p : ℝ) ^ (128 : ℕ) ≤ (2 : ℝ) ^ (logBits p + 1) := by
    exact_mod_cast (show p ^ 128 ≤ 2 ^ (logBits p + 1) by
      rw [logBits, Nat.log2_eq_log_two]
      exact (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) _).le)
  have hlo := Real.log_le_log (by positivity) h₁
  have hhi := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (by omega : 0 < p)) _) h₂
  simp only [Real.log_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] at hlo hhi
  have hlogLo : (69314 : ℝ) ≤ 100000 * Real.log 2 := by
    linarith only [Real.log_two_gt_d9]
  have hlogHi : 100000 * Real.log 2 ≤ (69315 : ℝ) := by
    linarith only [Real.log_two_lt_d9]
  constructor
  · linarith only [hlo, mul_le_mul_of_nonneg_right hlogLo (Nat.cast_nonneg (logBits p))]
  · linarith only [hhi, mul_le_mul_of_nonneg_right hlogHi
      (by positivity : 0 ≤ (logBits p : ℝ) + 1)]

private def massDenom (p : ℕ) : ℕ := 12800000 * (p - 1)

private def massLo (p : ℕ) : ℕ := scale * (69314 * logBits p) / massDenom p

private def massHi (p : ℕ) : ℕ := scale * (69315 * (logBits p + 1)) / massDenom p + 1

private theorem mass_bounds {p : ℕ} (hp : 2 ≤ p) :
    scaled (massLo p) ≤ Real.log p / ((p : ℝ) - 1) ∧
    Real.log p / ((p : ℝ) - 1) ≤ scaled (massHi p) := by
  have hp1 : 1 ≤ p := by omega
  have hsub : (0 : ℝ) ≤ (p : ℝ) - 1 := sub_nonneg.mpr (by exact_mod_cast hp1)
  have hd : 0 < massDenom p := Nat.mul_pos (by decide) (by omega)
  have h128 : (0 : ℝ) < 12800000 := by norm_num
  obtain ⟨hlo, hhi⟩ := log_bounds hp
  constructor
  · apply (scaled_floor_le _ _).trans
    have h := div_le_div_of_nonneg_right
      ((div_le_iff₀ h128).2 (hlo.trans (mul_comm (12800000 : ℝ) (Real.log p)).le)) hsub
    simpa only [massDenom, scaled_mul, scaled_self, one_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hp1, Nat.cast_one, div_div] using h
  · refine le_trans ?_ (le_scaled_of_le_mul hd (lt_succ_div_mul _ hd).le)
    have h := div_le_div_of_nonneg_right
      ((le_div_iff₀ h128).2 ((mul_comm (Real.log p) 12800000).le.trans hhi)) hsub
    simpa only [massDenom, scaled_mul, scaled_self, one_mul, Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_sub hp1, Nat.cast_add, Nat.cast_one, div_div] using h

private theorem density_ratio (s : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    scaled (s * (p - 1)) / (p : ℝ) = scaled s * (1 - 1 / (p : ℝ)) := by
  rw [scaled_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, mul_div_assoc, sub_div,
    div_self (Nat.cast_ne_zero.mpr (by omega : p ≠ 0))]

private structure FixedBounds where
  densityLo : ℕ
  densityHi : ℕ
  massLo : ℕ
  massHi : ℕ
  deriving DecidableEq

private noncomputable def BoundsAt (n : ℕ) (s : FixedBounds) : Prop :=
  scaled s.densityLo ≤ density n ∧ density n ≤ scaled s.densityHi ∧
  scaled s.massLo ≤ logMass n ∧ logMass n ≤ scaled s.massHi

private def step (p : ℕ) (s : FixedBounds) : FixedBounds :=
  if primeFlag p = 1 then
    ⟨s.densityLo * (p - 1) / p, (s.densityHi * (p - 1) + (p - 1)) / p,
      s.massLo + massLo p, s.massHi + massHi p⟩
  else s

private theorem bounds_step {n : ℕ} {s : FixedBounds} (hn : n < 65536) (hs : BoundsAt n s) :
    BoundsAt (n + 1) (step (n + 1) s) := by
  have hflag := primeFlag_eq (p := n + 1) (by omega)
  by_cases hp : (n + 1).Prime
  · have hp2 := hp.two_le
    have hfactor := Nat.one_sub_one_div_cast_nonneg (α := ℝ) (n + 1)
    have hdensity : density (n + 1) = density n * (1 - 1 / ((n + 1 : ℕ) : ℝ)) := by
      rw [density, primesLE_succ, ite_eq_left hp, Finset.prod_insert (notMem_primesLE n), mul_comm]
      rfl
    have hmass : logMass (n + 1) = logMass n +
        Real.log ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) := by
      rw [logMass, primesLE_succ, ite_eq_left hp, Finset.sum_insert (notMem_primesLE n), add_comm]
      rfl
    have hflagOne : primeFlag (n + 1) = 1 := hflag.trans (ite_eq_left hp)
    obtain ⟨hdLo, hdHi, hmLo, hmHi⟩ := hs
    simp only [step, ite_eq_left hflagOne, BoundsAt, hdensity, hmass, scaled_add]
    obtain ⟨htermLo, htermHi⟩ := mass_bounds hp2
    refine ⟨(scaled_floor_le _ _).trans ?_, (mul_le_mul_of_nonneg_right hdHi hfactor).trans ?_,
      _root_.add_le_add hmLo htermLo, _root_.add_le_add hmHi htermHi⟩
    · rw [density_ratio _ hp2]
      exact mul_le_mul_of_nonneg_right hdLo hfactor
    · rw [← density_ratio _ hp2]
      exact le_scaled_ceil _ (by omega)
  · have hdensity : density (n + 1) = density n := by
      rw [density, primesLE_succ, ite_eq_right hp]
      rfl
    have hmass : logMass (n + 1) = logMass n := by
      rw [logMass, primesLE_succ, ite_eq_right hp]
      rfl
    simpa only [step, hflag, ite_eq_right hp, ite_eq_right zero_ne_one, BoundsAt, hdensity, hmass]
      using hs

private def advance : ℕ → ℕ → FixedBounds → FixedBounds
  | 0, _, s => s
  | len + 1, n, s => advance len (n + 1) (step (n + 1) s)

private theorem bounds_advance (len n : ℕ) (s : FixedBounds) (hn : n + len ≤ 65536)
    (hs : BoundsAt n s) : BoundsAt (n + len) (advance len n s) := by
  induction len generalizing n s with
  | zero => simpa only [Nat.add_zero, advance] using hs
  | succ len ih =>
    rw [advance, show n + (len + 1) = n + 1 + len by omega]
    exact ih _ _ (by omega) (bounds_step (by omega) hs)

private theorem bounds_initial : BoundsAt 0 ⟨scale, scale, 0, 0⟩ := by
  norm_num [BoundsAt, density, logMass, scaled, scale]

-- Check a block at a time, so that the cost of reducing a single declaration is bounded.
private theorem certify {n : ℕ} {s t : FixedBounds} (hs : BoundsAt n s)
    (hn : n + 2048 ≤ 65536) (h : advance 2048 n s = t) : BoundsAt (n + 2048) t :=
  h ▸ bounds_advance 2048 n s hn hs

private theorem anchor1 :
    BoundsAt 2048 ⟨7345315184, 7345315440, 706438415233, 708110281388⟩ :=
  certify bounds_initial (by decide) (by decide +kernel)

private theorem anchor2 :
    BoundsAt 4096 ⟨6735672732, 6735673219, 775458238284, 777178029055⟩ :=
  certify anchor1 (by decide) (by decide +kernel)

private theorem anchor3 :
    BoundsAt 6144 ⟨6427035495, 6427036196, 815416185437, 817161955245⟩ :=
  certify anchor2 (by decide) (by decide +kernel)

private theorem anchor4 :
    BoundsAt 8192 ⟨6224997036, 6224997931, 843725682374, 845489158543⟩ :=
  certify anchor3 (by decide) (by decide +kernel)

private theorem anchor5 :
    BoundsAt 10240 ⟨6073439666, 6073440766, 866202671924, 867979820711⟩ :=
  certify anchor4 (by decide) (by decide +kernel)

private theorem anchor6 :
    BoundsAt 12288 ⟨5958278849, 5958280140, 884049488407, 885837261966⟩ :=
  certify anchor5 (by decide) (by decide +kernel)

private theorem anchor7 :
    BoundsAt 14336 ⟨5863696951, 5863698430, 899231997368, 901028655618⟩ :=
  certify anchor6 (by decide) (by decide +kernel)

private theorem anchor8 :
    BoundsAt 16384 ⟨5780451975, 5780453642, 913006416232, 914811016594⟩ :=
  certify anchor7 (by decide) (by decide +kernel)

private theorem anchor9 :
    BoundsAt 18432 ⟨5711152076, 5711153935, 924780139471, 926591441450⟩ :=
  certify anchor8 (by decide) (by decide +kernel)

private theorem anchor10 :
    BoundsAt 20480 ⟨5652221979, 5652224020, 935021416796, 936838483574⟩ :=
  certify anchor9 (by decide) (by decide +kernel)

private theorem anchor11 :
    BoundsAt 22528 ⟨5598566213, 5598568432, 944533422009, 946355791490⟩ :=
  certify anchor10 (by decide) (by decide +kernel)

private theorem anchor12 :
    BoundsAt 24576 ⟨5549276166, 5549278576, 953431967733, 955259254603⟩ :=
  certify anchor11 (by decide) (by decide +kernel)

private theorem anchor13 :
    BoundsAt 26624 ⟨5507596115, 5507598695, 961082384877, 962913865069⟩ :=
  certify anchor12 (by decide) (by decide +kernel)

private theorem anchor14 :
    BoundsAt 28672 ⟨5466705297, 5466708062, 968701544811, 970537170706⟩ :=
  certify anchor13 (by decide) (by decide +kernel)

private theorem anchor15 :
    BoundsAt 30720 ⟨5431824000, 5431826938, 975291689115, 977130876689⟩ :=
  certify anchor14 (by decide) (by decide +kernel)

private theorem anchor16 :
    BoundsAt 32768 ⟨5398041327, 5398044444, 981756515920, 983599175481⟩ :=
  certify anchor15 (by decide) (by decide +kernel)

private theorem anchor17 :
    BoundsAt 34816 ⟨5365524470, 5365527774, 988054926119, 989900948698⟩ :=
  certify anchor16 (by decide) (by decide +kernel)

private theorem anchor18 :
    BoundsAt 36864 ⟨5336867759, 5336871236, 993669447147, 995518450928⟩ :=
  certify anchor17 (by decide) (by decide +kernel)

private theorem anchor19 :
    BoundsAt 38912 ⟨5310153393, 5310157037, 998958051422, 1000809849181⟩ :=
  certify anchor18 (by decide) (by decide +kernel)

private theorem anchor20 :
    BoundsAt 40960 ⟨5284930862, 5284934678, 1004000854470, 1005855303481⟩ :=
  certify anchor19 (by decide) (by decide +kernel)

private theorem anchor21 :
    BoundsAt 43008 ⟨5258939175, 5258943175, 1009247715828, 1011104910595⟩ :=
  certify anchor20 (by decide) (by decide +kernel)

private theorem anchor22 :
    BoundsAt 45056 ⟨5237138409, 5237142575, 1013688562201, 1015548070777⟩ :=
  certify anchor21 (by decide) (by decide +kernel)

private theorem anchor23 :
    BoundsAt 47104 ⟨5216712891, 5216717221, 1017883458052, 1019745143490⟩ :=
  certify anchor22 (by decide) (by decide +kernel)

private theorem anchor24 :
    BoundsAt 49152 ⟨5195828138, 5195832642, 1022207199599, 1024071119916⟩ :=
  certify anchor23 (by decide) (by decide +kernel)

private theorem anchor25 :
    BoundsAt 51200 ⟨5176381143, 5176385810, 1026264464833, 1028130474492⟩ :=
  certify anchor24 (by decide) (by decide +kernel)

private theorem anchor26 :
    BoundsAt 53248 ⟨5157278610, 5157283455, 1030279590777, 1032147660660⟩ :=
  certify anchor25 (by decide) (by decide +kernel)

private theorem anchor27 :
    BoundsAt 55296 ⟨5139820893, 5139825903, 1033975136087, 1035845095673⟩ :=
  certify anchor26 (by decide) (by decide +kernel)

private theorem anchor28 :
    BoundsAt 57344 ⟨5121787847, 5121793039, 1037818832971, 1039690751484⟩ :=
  certify anchor27 (by decide) (by decide +kernel)

private theorem anchor29 :
    BoundsAt 59392 ⟨5105230661, 5105236024, 1041371347986, 1043245071365⟩ :=
  certify anchor28 (by decide) (by decide +kernel)

private theorem anchor30 :
    BoundsAt 61440 ⟨5090369765, 5090375295, 1044579580447, 1046454928918⟩ :=
  certify anchor29 (by decide) (by decide +kernel)

private theorem anchor31 :
    BoundsAt 63488 ⟨5075392770, 5075398464, 1047832325717, 1049709316935⟩ :=
  certify anchor30 (by decide) (by decide +kernel)

private theorem anchor_bounds :
    BoundsAt 65536 ⟨5061322518, 5061328377, 1050905800754, 1052784339808⟩ :=
  certify anchor31 (by decide) (by decide +kernel)

/-- At `n = 65536`, `density n * (logMass n + 1) ≤ 0.585` and
`0.518 ≤ density n * (logMass n - 0.22)`. -/
public theorem density_anchor :
    density 65536 * (logMass 65536 + 1) ≤ 0.585 ∧
    0.518 ≤ density 65536 * (logMass 65536 - 0.22) := by
  obtain ⟨hdLo, hdHi, hmLo, hmHi⟩ := anchor_bounds
  have hmass : logMass 65536 + 1 ≤ scaled 1052784339808 + 1 :=
    _root_.add_le_add hmHi (le_refl (1 : ℝ))
  have hmass0 : 0 ≤ logMass 65536 + 1 :=
    add_nonneg ((scaled_nonneg _).trans hmLo) zero_le_one
  constructor
  · calc
      _ ≤ scaled 5061328377 * (scaled 1052784339808 + 1) :=
        _root_.mul_le_mul hdHi hmass hmass0 (scaled_nonneg _)
      _ ≤ _ := by norm_num [scaled, scale]
  · calc
      0.518 ≤ scaled 5061322518 * (scaled 1050905800754 - 0.22) := by norm_num [scaled, scale]
      _ ≤ _ := _root_.mul_le_mul hdLo (_root_.sub_le_sub_right hmLo (0.22 : ℝ))
        (by norm_num [scaled, scale]) ((scaled_nonneg _).trans hdLo)

end Nat.SquareInterval
