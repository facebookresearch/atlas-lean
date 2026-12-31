/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Tail estimate for a straight segment of a Δ-contour

This module proves `WantedExt.Combinatorics.rectilinearContourKernelTail`, bounding the integral
of $t^c (1 + t \cos \varphi / n)^{-n}$ over $[(\log n)^2, E n]$ by $n^{-2}$ for all sufficiently
large $n$.
-/

@[expose] public section

open Filter

namespace WantedExt.Combinatorics

private lemma half_le_log_one_add {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at h
  have hfrac : (1 + x)⁻¹ - 1 = -x / (1 + x) := by
    field_simp
    ring
  rw [hfrac, neg_div] at h
  have hle : x / 2 ≤ x / (1 + x) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  linarith

private lemma log_sq_le_mul_eventually {E : ℝ} (hE : 0 < E) :
    ∀ᶠ n : ℕ in atTop, (Real.log n) ^ 2 ≤ E * n := by
  have hbound : ∀ n : ℕ, 1 ≤ n → Real.log n ≤ 4 * (n : ℝ) ^ ((1 : ℝ) / 4) := by
    intro n hn
    have hpos : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : Real.log ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos _)
    rw [Real.log_rpow hpos] at hq
    linarith
  have ht : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ (16 / E) ^ 2 ≤ (n : ℝ) := by
    refine Filter.Eventually.and (eventually_ge_atTop 1) ?_
    exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop ((16 / E) ^ 2)
  filter_upwards [ht] with n ⟨hn1, hn2⟩
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn1)
  have h1 : (Real.log n) ^ 2 ≤ 16 * ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
    have := hbound n hn1
    nlinarith
  have hpow : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hpos.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt : 16 / E ≤ Real.sqrt n := by
    rw [show 16 / E = Real.sqrt ((16 / E) ^ 2) from
      (Real.sqrt_sq (by positivity)).symm]
    exact Real.sqrt_le_sqrt hn2
  have h2 : 16 * Real.sqrt n ≤ E * n := by
    have hmul : 16 ≤ E * Real.sqrt n := by
      have := mul_le_mul_of_nonneg_left hsqrt hE.le
      field_simp at this
      linarith
    have hsq : Real.sqrt n * Real.sqrt n = (n : ℝ) := Real.mul_self_sqrt hpos.le
    calc 16 * Real.sqrt n
        ≤ (E * Real.sqrt n) * Real.sqrt n := by gcongr
      _ = E * n := by rw [mul_assoc, hsq]
  linarith [h1, hpow ▸ h1, h2]

/-- For fixed real numbers `φ`, `c` and `E` with $0 < φ < π/2$ and $0 < E < 1/(4\cos φ)$,
the integral of $t^c (1 + t\cos φ/n)^{-n}$ from $(\log n)^2$ to $En$ is strictly less
than $n^{-2}$ for all sufficiently large natural numbers `n`.

Source: [P. Flajolet and A. Odlyzko, *Singularity Analysis of Generating Functions*
(SIAM J. Discrete Math. 3 (1990), §2, proof of Corollary 1, p. 224,
(2.22)–(2.23))][flajolet1990singularity]. The elementary pointwise bound via
$\log(1 + x) \ge x / 2$ and a constant upper bound on the integrand is derived here. -/
theorem rectilinearContourKernelTail (φ c E : ℝ) (hφ : 0 < φ) (hφ' : φ < Real.pi / 2)
    (hE : 0 < E) (hE' : E < 1 / (4 * Real.cos φ)) :
    ∀ᶠ n : ℕ in atTop,
      (∫ t in (Real.log n) ^ 2..E * n, t ^ c * (1 + t * Real.cos φ / n) ^ (-(n : ℤ))) <
        (n : ℝ) ^ (-2 : ℤ) := by
  set α : ℝ := Real.cos φ
  have hα : 0 < α := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ'⟩
  have hEα : E * α ≤ 1 := by
    have h1 : E * (4 * α) < 1 := by
      have := mul_lt_mul_of_pos_right hE' (by positivity : 0 < 4 * α)
      field_simp at this
      linarith
    nlinarith
  set k : ℝ := max c 0
  have hk_nn : 0 ≤ k := le_max_right c 0
  have hck : c ≤ k := le_max_left c 0
  set L : ℝ := max 1 (max (4 * (k + 3) / α) (4 * max ((k + 1) * Real.log E) 0 / α))
  have hlog_ev : ∀ᶠ n : ℕ in atTop, L < Real.log n :=
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop L
  filter_upwards [hlog_ev, log_sq_le_mul_eventually hE, eventually_ge_atTop 1] with
    n hlog hle hn1
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hL1 : 1 ≤ L := le_max_left _ _
  have hlog1 : 1 ≤ Real.log n := by linarith
  have ha1 : 1 ≤ (Real.log n) ^ 2 := by nlinarith
  have ha_pos : 0 < (Real.log n) ^ 2 := by linarith
  have hb_pos : 0 < E * n := by linarith
  set f : ℝ → ℝ := fun t => t ^ c * (1 + t * α / n) ^ (-(n : ℤ))
  set M : ℝ := (E * n) ^ k * Real.exp (-α * (Real.log n) ^ 2 / 2)
  have hf_cont : ContinuousOn f (Set.uIcc ((Real.log n) ^ 2) (E * n)) := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hbase_pos : 0 < 1 + t * α / n := by positivity
    refine ContinuousAt.continuousWithinAt ?_
    refine (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl ht_pos.ne')).mul ?_
    refine ContinuousAt.zpow₀ ?_ _ (Or.inl hbase_pos.ne')
    fun_prop
  have hf_int : IntervalIntegrable f MeasureTheory.volume ((Real.log n) ^ 2) (E * n) :=
    hf_cont.intervalIntegrable
  have hf_le : ∀ t ∈ Set.Icc ((Real.log n) ^ 2) (E * n), f t ≤ M := by
    intro t ht
    have ht1 : 1 ≤ t := le_trans ha1 ht.1
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht1
    have hx0 : 0 ≤ t * α / n := by positivity
    have hx1 : t * α / n ≤ 1 := by
      have : t * α / n ≤ E * n * α / n := by gcongr; exact ht.2
      rw [show E * n * α / n = E * α by field_simp] at this
      exact this.trans hEα
    have hbase_pos : 0 < 1 + t * α / n := by linarith
    have hker : (1 + t * α / n) ^ (-(n : ℤ)) ≤ Real.exp (-α * (Real.log n) ^ 2 / 2) := by
      rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, Real.rpow_def_of_pos hbase_pos,
        ← Real.exp_neg]
      apply Real.exp_le_exp.mpr
      have hlogx : (t * α / n) / 2 ≤ Real.log (1 + t * α / n) := half_le_log_one_add hx0 hx1
      have hmul := mul_le_mul_of_nonneg_right hlogx hpos.le
      have hsimp : (t * α / n) / 2 * n = α * t / 2 := by field_simp
      rw [hsimp] at hmul
      have ht_lo : α * (Real.log n) ^ 2 / 2 ≤ α * t / 2 := by
        have := ht.1; nlinarith
      linarith
    have htc : t ^ c ≤ (E * n) ^ k :=
      (Real.rpow_le_rpow_of_exponent_le ht1 hck).trans
        (Real.rpow_le_rpow ht_pos.le ht.2 hk_nn)
    exact mul_le_mul htc hker (by positivity) (by positivity)
  have hint_le : (∫ t in (Real.log n) ^ 2..E * n, f t) ≤
      (E * n) ^ (k + 1) * Real.exp (-α * (Real.log n) ^ 2 / 2) := by
    calc (∫ t in (Real.log n) ^ 2..E * n, f t)
        ≤ ∫ _t in (Real.log n) ^ 2..E * n, M :=
          intervalIntegral.integral_mono_on hle hf_int intervalIntegrable_const hf_le
      _ = (E * n - (Real.log n) ^ 2) * M := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
      _ ≤ (E * n) * M := by
          have hM_nn : 0 ≤ M := by positivity
          have ha_nn : 0 ≤ (Real.log n) ^ 2 := ha_pos.le
          nlinarith
      _ = (E * n) ^ (k + 1) * Real.exp (-α * (Real.log n) ^ 2 / 2) := by
          rw [Real.rpow_add hb_pos, Real.rpow_one]
          ring
  have hM_lt : (E * n) ^ (k + 1) * Real.exp (-α * (Real.log n) ^ 2 / 2) <
      (n : ℝ) ^ (-2 : ℤ) := by
    have hL2 : 4 * (k + 3) / α ≤ L := (le_max_left _ _).trans (le_max_right _ _)
    have hL3 : 4 * max ((k + 1) * Real.log E) 0 / α ≤ L :=
      (le_max_right _ _).trans (le_max_right _ _)
    have h1 : (k + 3) * Real.log n < α / 4 * (Real.log n) ^ 2 := by
      have hstrict : 4 * (k + 3) < α * Real.log n := by
        have h2 := mul_le_mul_of_nonneg_left hL2 hα.le
        field_simp at h2
        have h3 := mul_lt_mul_of_pos_left hlog hα
        linarith
      nlinarith
    have h2 : (k + 1) * Real.log E < α / 4 * (Real.log n) ^ 2 := by
      have hmax : (k + 1) * Real.log E ≤ max ((k + 1) * Real.log E) 0 := le_max_left _ _
      have h3 := mul_le_mul_of_nonneg_left hL3 hα.le
      field_simp at h3
      have h4 := mul_lt_mul_of_pos_left hlog hα
      have h5 : Real.log n ≤ (Real.log n) ^ 2 := by nlinarith
      have h6 : α * Real.log n ≤ α * (Real.log n) ^ 2 := by nlinarith
      linarith
    have hLHS : (E * n) ^ (k + 1) * Real.exp (-α * (Real.log n) ^ 2 / 2) =
        Real.exp ((k + 1) * (Real.log E + Real.log n) - α * (Real.log n) ^ 2 / 2) := by
      rw [Real.rpow_def_of_pos hb_pos, Real.log_mul hE.ne' hpos.ne', ← Real.exp_add]
      ring_nf
    have hRHS : (n : ℝ) ^ (-2 : ℤ) = Real.exp (-2 * Real.log n) := by
      rw [show (-2 : ℤ) = ((-2 : ℝ) |> fun _ => (-2 : ℤ)) from rfl,
        ← Real.rpow_intCast, Real.rpow_def_of_pos hpos]
      norm_num
      ring_nf
    rw [hLHS, hRHS]
    exact Real.exp_lt_exp.mpr (by linarith)
  exact lt_of_le_of_lt hint_le hM_lt

end WantedExt.Combinatorics
