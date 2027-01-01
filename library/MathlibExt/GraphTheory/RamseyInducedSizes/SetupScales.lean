/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Uniform constants for the discrepancy configuration

Polynomially many neighbourhood tests survive both samples. The quantile gap for linear-sized
rank groups with square-root multiplicities gives a three-halves-power discrepancy, uniformly
over the cross-edge coefficient once that coefficient is at least one half.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Filter

/-- Both capture losses are below one half eventually, uniformly for samples `l ≥ c n` and
families of at most `66 n^130` tests, for fixed positive `δ,c`. -/
public theorem eventually_capture_losses (c δ : ℝ) (hc : 0 < c) (hδ : 0 < δ) : ∀ᶠ n : ℕ in atTop,
    ∀ l f : ℕ, c * n ≤ l → f ≤ 66 * n ^ 130 →
      (f : ℝ) * Real.exp (-(δ ^ 2 * (2 * l)) / 16) < 1 / 2 ∧
      (f : ℝ) * Real.exp (-((δ / 2) ^ 2 * l) / 16) < 1 / 2 := by
  let g := δ ^ 2 * c / 64
  have hg : 0 < g := by dsimp only [g]; positivity
  have havg := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 130 g hg
  have ht := havg.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1/132))] with n hn
  change (n : ℝ) ^ (130 : ℝ) * Real.exp (-g * n) < 1/132 at hn
  rw [Real.rpow_ofNat] at hn
  intro l f hl hf
  have hlin := mul_le_mul_of_nonneg_left hl (sq_nonneg δ)
  have hf' : (f : ℝ) ≤ 66 * (n : ℝ) ^ (130 : ℕ) := by exact_mod_cast hf
  have hbound (a : ℝ) (ha : a ≤ -g * n) : (f : ℝ) * Real.exp a < 1 / 2 := by
    apply lt_of_le_of_lt (mul_le_mul hf' (Real.exp_le_exp.mpr ha) (Real.exp_pos _).le
      (by positivity))
    linarith only [hn]
  constructor <;> apply hbound <;> dsimp only [g] <;>
    nlinarith only [hlin, mul_nonneg (sq_nonneg δ) (Nat.cast_nonneg (α := ℝ) l)]

/-- For a linear rank size `s = ⌊c n⌋`, with fixed `c,η > 0`, `N ≤ n` and `b^5 ≤ N`, the
quantile discrepancy lower bound is at least `γ n^(3/2)` for one fixed `γ > 0`, simultaneously
for every positive `N` and every coefficient `α ≥ 1/2`. -/
public theorem exists_discrepancy_scale (c η : ℝ) (hc : 0 < c) (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ n : ℕ in atTop, ∀ N b : ℕ, 0 < N → N ≤ n → b ^ 5 ≤ N →
      ∀ α : ℝ, 1 / 2 ≤ α →
        let s : ℝ := ⌊c * n⌋₊
        let B : ℝ := 4 * (2 * b + 20 * N / (η * Real.sqrt N))
        γ * (n : ℝ) ^ (3/2 : ℝ) ≤ α / 4 * (s ^ 2 / B - s) := by
  let β := 8 + 80 / η
  have hβ : 0 < β := by dsimp only [β]; positivity
  refine ⟨c^2 / (64 * β), by positivity, ?_⟩
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (8 * β / c),
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/c), eventually_ge_atTop 1]
    with n hnroot hnlin hn N b hN hNn hbn α hα
  let s : ℝ := ⌊c * n⌋₊
  let z := Real.sqrt n
  let B : ℝ := 4 * (2 * b + 20 * N / (η * Real.sqrt N))
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hB : 0 < B := by dsimp only [B]; positivity
  have hz : 0 < z := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hzn : z ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hra : 8 * β ≤ z * c := (div_le_iff₀ hc).mp (by simpa only [z, Real.sqrt_eq_rpow,
    Function.comp_apply] using hnroot)
  have hca := (div_le_iff₀ hc).mp (show 2/c ≤ (n : ℝ) from hnlin)
  have hs1 : s ≤ c * n := Nat.floor_le (by positivity)
  have hs2 : c * n / 2 ≤ s := by
    have hh := Nat.lt_floor_add_one (c * (n : ℝ))
    change c * n < s + 1 at hh
    linarith only [hh, hca]
  have hbb : b ^ 2 ≤ n := by
    obtain rfl | hb := Nat.eq_zero_or_pos b
    · simp
    · exact (Nat.pow_le_pow_right hb (by decide : 2 ≤ 5)).trans (hbn.trans hNn)
  have hbz : (b : ℝ) ≤ z := (Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _)).mpr
    (by exact_mod_cast hbb)
  have hfrac : (N : ℝ) / (η * Real.sqrt N) = Real.sqrt N / η := by
    apply (div_eq_div_iff (mul_ne_zero hη.ne' (Real.sqrt_pos.mpr hNpos).ne') hη.ne').mpr
    rw [mul_left_comm, Real.mul_self_sqrt hNpos.le, mul_comm]
  have hBs : B ≤ β * z := by
    dsimp only [B, β]
    rw [mul_div_assoc 20, hfrac]
    have hsn : Real.sqrt N ≤ z := Real.sqrt_le_sqrt (Nat.cast_le.mpr hNn)
    calc
      _ ≤ 4 * (2 * z + 20 * (z / η)) := by gcongr
      _ = _ := by ring
  have hbase : c^2 / (4*β) * n * z ≤ s^2 / B := by
    apply (le_div_iff₀ hB).mpr
    calc
      _ ≤ c^2 / (4*β) * n * z * (β*z) := mul_le_mul_of_nonneg_left hBs (by positivity)
      _ = (c * n / 2)^2 := by field_simp; nlinarith only [hzn]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hs2 2
  have hcost : s ≤ c^2 / (8*β) * n * z := by
    apply hs1.trans
    apply le_of_mul_le_mul_right (a := 8*β) _ (by positivity)
    field_simp
    linarith only [hra]
  have htwice : c^2 / (4*β) * n * z = 2 * (c^2 / (8*β) * n * z) := by field_simp; norm_num
  rw [htwice] at hbase
  have hdiff : c^2 / (8*β) * n * z ≤ s^2 / B - s := by linarith only [hbase, hcost]
  have hpos : 0 ≤ s^2 / B - s := (by positivity : 0 ≤ c^2 / (8*β) * n * z).trans hdiff
  have hpow : (n : ℝ) ^ (3/2 : ℝ) = n * z := by
    dsimp only [z]
    rw [show (3/2 : ℝ) = 1 + 1/2 by norm_num, Real.rpow_add (Nat.cast_pos.mpr hn), Real.rpow_one,
      Real.sqrt_eq_rpow]
  change c^2 / (64*β) * (n : ℝ) ^ (3/2 : ℝ) ≤ α / 4 * (s^2 / B - s)
  rw [hpow, show c^2 / (64*β) * (n * z) = (c^2 / (8*β) * n * z) / 8 by field_simp; norm_num]
  nlinarith only [hdiff, mul_nonneg (sub_nonneg.mpr hα) hpos]

end MathlibExt.GraphTheory.RamseyInducedSizes
