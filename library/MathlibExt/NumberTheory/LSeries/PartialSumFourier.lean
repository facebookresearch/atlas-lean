/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.NumberTheory.LSeries.Basic
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# The Fourier transform of a weighted summatory function

Fix a real `c ≥ 1` and complex coefficients `a` with `∑_{j=1}^n |aⱼ| ≤ n^(c-1)` for every
natural `n`. The function equal to `exp(-cv) ∑_{1 ≤ j ≤ exp v} aⱼ` for `v > 0` and zero
elsewhere is integrable and square integrable on the real line. Abel summation and an
exponential change of variables identify its Fourier transform at each real `t` with
`LSeries a s / s` on the line `s = c + 2πit`.
-/

open Complex MeasureTheory Set Filter Asymptotics
open scoped FourierTransform

namespace LSeries

/-- For `c ≥ 1`, suppose the partial sums of the absolute values of complex coefficients
are at most `n^(c-1)` for every natural `n`. The summatory function at `exp v`, multiplied
by `exp(-cv)` on `v > 0` and extended by zero, is integrable and square integrable on `ℝ`.
Its Fourier transform at `t` equals `LSeries a s / s` with `s = c + 2πit`. -/
public theorem exists_fourier_partial_sum {a : ℕ → ℂ} {c : ℝ} (hc : 1 ≤ c)
    (ha : ∀ n : ℕ, ∑ j ∈ Finset.Icc 1 n, ‖a j‖ ≤ (n : ℝ) ^ (c - 1)) :
    ∃ f : ℝ → ℂ, Integrable f ∧ MemLp f 2 ∧
      (∀ v : ℝ, f v = if 0 < v then (Real.exp (-c * v) : ℂ) *
        ∑ j ∈ Finset.Icc 1 ⌊Real.exp v⌋₊, a j else 0) ∧
      (∀ t : ℝ, 𝓕 f t = LSeries a (c + (2 * Real.pi * t : ℝ) * I) /
        (c + (2 * Real.pi * t : ℝ) * I)) := by
  let S (n : ℕ) := ∑ j ∈ Finset.Icc 1 n, a j
  let g (v : ℝ) := (Real.exp (-c * v) : ℂ) * S ⌊Real.exp v⌋₊
  let f := (Ioi 0).indicator g
  have h0 : 0 ≤ c - 1 := sub_nonneg.mpr hc
  have hm : Measurable f := by
    have hS : Measurable (fun v => S ⌊Real.exp v⌋₊) :=
      (measurable_of_countable S).comp Real.continuous_exp.measurable.nat_floor
    exact (Measurable.mul (by fun_prop) hS).indicator measurableSet_Ioi
  let E := (Ioi 0).indicator fun v : ℝ => Real.exp (-v)
  have hE : Integrable E := (integrableOn_exp_neg_Ioi 0).integrable_indicator measurableSet_Ioi
  have hb (v : ℝ) : ‖f v‖ ≤ E v ∧ E v ≤ 1 := by
    by_cases hv : v ∈ Ioi (0 : ℝ)
    · simp only [f, E, indicator_of_mem hv, g, norm_mul,
        Complex.norm_of_nonneg (Real.exp_pos _).le]
      refine ⟨?_, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt hv))⟩
      have hs : ‖S ⌊Real.exp v⌋₊‖ ≤ Real.exp v ^ (c - 1) :=
        (norm_sum_le _ _).trans ((ha _).trans
          (Real.rpow_le_rpow (by positivity) (Nat.floor_le (Real.exp_pos v).le) h0))
      refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_
      rw [← Real.exp_mul, ← Real.exp_add]
      congr 1
      ring
    · simp [f, E, hv]
  have hi := hE.mono' hm.aestronglyMeasurable (Eventually.of_forall fun v => (hb v).1)
  have hi₂ : MemLp f 2 := by
    apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
    refine hE.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
    change ‖‖f v‖ ^ 2‖ ≤ E v
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [(hb v).1, (hb v).2, norm_nonneg (f v)]
  refine ⟨f, hi, hi₂, fun v => by simp [f, g, S, Set.indicator], fun t => ?_⟩
  let s : ℂ := c + (2 * Real.pi * t : ℝ) * I
  have hs : c - 1 < s.re := by simp [s]
  have hs0 : s ≠ 0 := fun e => by rw [e, zero_re] at hs; linarith
  have hO : (fun n => ∑ j ∈ Finset.Icc 1 n, ‖a j‖) =O[atTop] fun n => (n : ℝ) ^ (c - 1) := by
    apply isBigO_of_le
    intro n
    rw [Real.norm_of_nonneg (by positivity : 0 ≤ ∑ j ∈ Finset.Icc 1 n, ‖a j‖)]
    exact (ha _).trans (Real.le_norm_self _)
  change 𝓕 f t = LSeries a s / s
  rw [LSeries_eq_mul_integral' a h0 hs hO, mul_div_cancel_left₀ _ hs0,
    Real.fourier_real_eq_integral_exp_smul]
  let H (x : ℝ) := S ⌊x⌋₊ * (x : ℂ) ^ (-(s + 1))
  have hsub := integral_comp_exp_Ioi H 0
  rw [Real.exp_zero] at hsub
  refine Eq.trans ?_ hsub
  rw [← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  by_cases hv : v ∈ Ioi (0 : ℝ)
  · simp only [f, g, H, indicator_of_mem hv, smul_eq_mul, Complex.real_smul,
      cpow_def_of_ne_zero (ofReal_ne_zero.mpr (Real.exp_pos v).ne'),
      ← ofReal_log (Real.exp_pos v).le, Real.log_exp]
    rw [ofReal_exp, ofReal_exp, ← mul_assoc, ← exp_add, mul_left_comm _ (S _), ← exp_add,
      mul_comm (S _)]
    congr 2
    dsimp [s]
    push_cast
    ring
  · simp [f, hv]

end LSeries
