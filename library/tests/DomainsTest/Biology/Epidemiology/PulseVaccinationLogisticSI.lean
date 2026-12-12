/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Tests for the pulse-vaccinated SI model with logistic susceptibles

* `P`: `A = 3`, `β₀ = 4`, `σ = 1/2`, `g = 11/2`, so that `S_c = 3/2` and `R₀ = 2`, with the
  period `T₀ = (2/3) log 3` (`e^{A T₀} = 9`): `p₁(T₀) = 8/9` and `p₂(T₀) = 2/3`; for `p = 3/4`,
  `F_S(2) = 27/38`, `x₁* = 15/32 = 𝒮(0)`, `𝒮 = 15/14` at `T₀/2`, `3 T₀/2` and `-T₀/2`, and
  `R_p = log (9/4) / log 3`; `R_p = 2` for `p = 0`; `λ₁ = 12/5` along the state
  `3 t / (2 T₀)` for `p = 1/5`, and `λ₂ = 81` along the state `6 t / T₀`.
* Solutions of system (8), proved from the definition: the endemic equilibrium `(3/2, 3/8)` for
  `t ≥ 0`, extended by `0` to negative times, without vaccination; and, for `p = 1`, the same
  equilibrium until `T₀` followed by `S = 0` and `I = (3/8) e^{-6 (t - T₀)}`.
* Pairs that fail one named clause of `Params.IsSolution`: `S = 5` and susceptibles jumping
  inside `(0, T₀)` (the susceptible equation), `I = 5` and infected jumping inside `(0, T₀)`
  (the infected equation), a value moved at `t = 0` in `S` or in `I` and, for `Pz`
  (`σ + g = 0`), infected leaving `0` just after `T₀` (right continuity), `S = 3` with `p = 1/2`
  (the pulse), and, for `Pz`, infected jumping from `0` to `5` at `T₀` (continuity of the
  infected at the pulse).
* The variational equation: along the constant state `3/2`, where both diagonal coefficients
  vanish, `s = 5 - 12 t`, `i = 2` (extended by `0` to negative times) without vaccination and,
  for `p = 1`, `s = 5` until `T₀` and `0` afterwards with `i = 0`, are solutions; so is a pair
  along the state `3/2` until `T₀` and `0` afterwards. Pairs that fail one named clause of
  `Params.IsLinearizedSolution` follow the same pattern, and further pairs fail a clause only at or
  after the first pulse time `T₀`: the equation for `s` or for `i` on `(T₀, 2 T₀)`, the right
  continuity of `s` at `T₀`, the pulse of `s` at `2 T₀` (for `p = 1/2`) and the continuity of `i`
  at `2 T₀`.
-/

@[expose] public section

open Real Set Filter Topology MeasureTheory
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSI

/-- `A = 3`, `β₀ = 4`, `σ = 1/2`, `g = 11/2`: `σ + g = 6`, `S_c = 3/2` and `R₀ = 2`. -/
noncomputable def P : Params := ⟨3, 4, 1 / 2, 11 / 2⟩

/-- `A = 3`, `β₀ = 4`, `σ = 2/3`, `g = -2/3`: `σ + g = 0`, so the infected equation has no removal
term. -/
noncomputable def Pz : Params := ⟨3, 4, 2 / 3, -2 / 3⟩

/-- The period `T₀ = (2/3) log 3`, so that for `P`, `e^{A T₀} = 9` and `e^{(A - S_c) T₀} = 3`. -/
noncomputable def T₀ : ℝ := 2 * log 3 / 3

private theorem T₀_pos : 0 < T₀ := by
  have := log_pos (by norm_num : (1 : ℝ) < 3)
  rw [T₀]; positivity

private theorem exp_nat_log (k : ℕ) : exp (k * log 3) = 3 ^ k := by
  rw [← log_pow, exp_log (by positivity)]

private theorem exp_A_T₀ : exp (P.A * T₀) = 9 := by
  have : P.A * T₀ = (2 : ℕ) * log 3 := by simp only [P, T₀]; push_cast; ring
  rw [this, exp_nat_log]; norm_num

example : P.criticalLevel = 3 / 2 := by norm_num [Params.criticalLevel, P]

example : P.basicReproductionNumber = 2 := by norm_num [Params.basicReproductionNumber, P]

example : P.p₁ T₀ = 8 / 9 := by
  rw [Params.p₁, exp_neg, exp_A_T₀]; norm_num

example : P.p₂ T₀ = 2 / 3 := by
  have hc : P.criticalLevel = 3 / 2 := by norm_num [Params.criticalLevel, P]
  have : (P.A - P.criticalLevel) * T₀ = (1 : ℕ) * log 3 := by
    rw [hc]; simp only [P, T₀]; push_cast; ring
  rw [Params.p₂, this, exp_neg, exp_nat_log]; norm_num

example : P.strobe T₀ (3 / 4) 2 = 27 / 38 := by
  rw [Params.strobe, exp_A_T₀]; norm_num [P]

example : P.fixedPoint T₀ (3 / 4) = 15 / 32 := by
  rw [Params.fixedPoint, exp_A_T₀]; norm_num [P]

private theorem diseaseFree_at (t : ℝ) (k : ℤ) (hk : ⌊t / T₀⌋ = k) (ht : t - k * T₀ = T₀ / 2) :
    P.diseaseFree T₀ (3 / 4) t = 15 / 14 := by
  have he : P.A * (T₀ - (t - k * T₀)) = (1 : ℕ) * log 3 := by
    rw [ht]; simp only [P, T₀]; push_cast; ring
  rw [Params.diseaseFree, hk, he, exp_nat_log, exp_A_T₀]
  norm_num [P]

example : P.diseaseFree T₀ (3 / 4) (T₀ / 2) = 15 / 14 := by
  apply diseaseFree_at _ 0 _ (by simp)
  have : T₀ / 2 / T₀ = 1 / 2 := by field_simp [T₀_pos.ne']
  rw [Int.floor_eq_iff, this]; norm_num

example : P.diseaseFree T₀ (3 / 4) (3 * T₀ / 2) = 15 / 14 := by
  apply diseaseFree_at _ 1 _ (by push_cast; ring)
  have : 3 * T₀ / 2 / T₀ = 3 / 2 := by field_simp [T₀_pos.ne']
  rw [Int.floor_eq_iff, this]; norm_num

example : P.diseaseFree T₀ (3 / 4) (-(T₀ / 2)) = 15 / 14 := by
  apply diseaseFree_at _ (-1) _ (by push_cast; ring)
  have : -(T₀ / 2) / T₀ = -(1 / 2) := by field_simp [T₀_pos.ne']
  rw [Int.floor_eq_iff, this]; norm_num

example : P.diseaseFree T₀ (3 / 4) 0 = 15 / 32 := by
  have he : P.A * (T₀ - (0 - ((0 : ℤ) : ℝ) * T₀)) = (2 : ℕ) * log 3 := by
    simp only [P, T₀]; push_cast; ring
  rw [Params.diseaseFree, zero_div, Int.floor_zero, he, exp_nat_log, exp_A_T₀]
  norm_num [P]

example : P.pulseReproductionNumber T₀ 0 = 2 := by
  have h : (fun t => P.diseaseFree T₀ 0 t) = fun _ => 3 := by
    funext t
    rw [Params.diseaseFree, exp_A_T₀]
    norm_num [P]
  rw [Params.pulseReproductionNumber, h, intervalIntegral.integral_const, smul_eq_mul]
  have := T₀_pos
  norm_num [Params.criticalLevel, P]
  field_simp

example : P.floquetSusceptible T₀ (1 / 5) (fun t => 3 * t / (2 * T₀)) = 12 / 5 := by
  have hT := T₀_pos
  have hi : ∫ t in (0 : ℝ)..T₀, 3 * t / (2 * T₀) = 3 * T₀ / 4 := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  have : P.A * T₀ - 2 * ∫ t in (0 : ℝ)..T₀, 3 * t / (2 * T₀) = (1 : ℕ) * log 3 := by
    rw [hi]; simp only [P, T₀]; push_cast; ring
  rw [Params.floquetSusceptible, this, exp_nat_log]; norm_num

example : P.floquetInfected T₀ (fun t => 6 * t / T₀) = 81 := by
  have hT := T₀_pos
  have hi : ∫ t in (0 : ℝ)..T₀, 6 * t / T₀ = 3 * T₀ := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_const_mul, integral_id]
    field_simp
    ring
  have : P.β₀ * (∫ t in (0 : ℝ)..T₀, 6 * t / T₀) - (P.σ + P.g) * T₀ = (4 : ℕ) * log 3 := by
    rw [hi]; simp only [P, T₀]; push_cast; ring
  rw [Params.floquetInfected, this, exp_nat_log]; norm_num

/-- For `p = 3/4`, `∫₀^{T₀} 𝒮 = log 18 - log 8 = log (9/4)`, so `R_p = log (9/4) / log 3`. -/
example : P.pulseReproductionNumber T₀ (3 / 4) = log (9 / 4) / log 3 := by
  have hT := T₀_pos
  have hl := log_pos (by norm_num : (1 : ℝ) < 3)
  set g : ℝ → ℝ := fun s => 15 / (5 + 3 * exp (3 * (T₀ - s))) with hg
  have hg_eq : ∀ s ∈ Ico 0 T₀, P.diseaseFree T₀ (3 / 4) s = g s := by
    intro s hs
    have hfl : ⌊s / T₀⌋ = 0 := by
      rw [Int.floor_eq_iff]
      constructor
      · simpa using div_nonneg hs.1 hT.le
      · simpa using (div_lt_one hT).2 hs.2
    rw [Params.diseaseFree, hfl, exp_A_T₀]
    simp only [P, hg, Int.cast_zero, zero_mul, sub_zero]
    have := exp_pos (3 * (T₀ - s))
    field_simp
    ring
  have hG : ∀ s ∈ uIcc 0 T₀, HasDerivAt (fun s => log (5 * exp (3 * s) + 27)) (g s) s := by
    intro s _
    have hd : HasDerivAt (fun s => 5 * exp (3 * s) + 27) (5 * (exp (3 * s) * 3)) s := by
      have := ((hasDerivAt_id s).const_mul 3).exp.const_mul 5
      simpa using this.add_const 27
    have hpos : 0 < 5 * exp (3 * s) + 27 := by positivity
    convert hd.log hpos.ne' using 1
    have h3 : exp (3 * (T₀ - s)) = 9 / exp (3 * s) := by
      rw [show 3 * (T₀ - s) = (2 : ℕ) * log 3 - 3 * s by simp only [T₀]; push_cast; ring,
        exp_sub, exp_nat_log]; norm_num
    simp only [hg, h3]
    have := exp_pos (3 * s)
    field_simp
    ring
  have hgc : ContinuousOn g (uIcc 0 T₀) :=
    ContinuousOn.div continuousOn_const (by fun_prop) fun s _ => by positivity
  have hint : ∫ t in (0 : ℝ)..T₀, P.diseaseFree T₀ (3 / 4) t = log (9 / 4) := by
    rw [intervalIntegral.integral_congr_ae (g := g) ?_,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG hgc.intervalIntegrable]
    · have h3 : exp (3 * T₀) = 9 := by
        rw [show 3 * T₀ = (2 : ℕ) * log 3 by simp only [T₀]; push_cast; ring, exp_nat_log]
        norm_num
      rw [h3, mul_zero, exp_zero, ← log_div (by norm_num) (by norm_num)]
      norm_num
    · filter_upwards [(Set.countable_singleton T₀).ae_notMem volume] with t ht hmem
      rw [uIoc_of_le hT.le] at hmem
      exact hg_eq t ⟨hmem.1.le, lt_of_le_of_ne hmem.2 ht⟩
  rw [Params.pulseReproductionNumber, hint]
  have hc : P.criticalLevel * T₀ = log 3 := by
    simp only [Params.criticalLevel, P, T₀]; ring
  rw [hc, one_div_mul_eq_div]

private theorem hasDerivAt_of_eqOn {f : ℝ → ℝ} {c t : ℝ} {s : Set ℝ} (hs : s ∈ 𝓝 t)
    (h : EqOn f (fun _ => c) s) : HasDerivAt f 0 t :=
  (hasDerivAt_const t c).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem hs h)

private theorem mul_T₀_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * T₀ := mul_nonneg n.cast_nonneg T₀_pos.le

/-- The endemic equilibrium `(S_c, (A - S_c) / β₀) = (3/2, 3/8)` for `t ≥ 0`, extended by `0` to
negative times, is a solution without vaccination. -/
theorem isSolution_endemic : P.IsSolution T₀ 0 (fun t => if 0 ≤ t then 3 / 2 else 0)
    (fun t => if 0 ≤ t then 3 / 8 else 0) where
  hasDerivAt_S n t ht := by
    have ht0 : 0 < t := lt_of_le_of_lt (mul_T₀_nonneg n) ht.1
    convert hasDerivAt_of_eqOn (f := fun t : ℝ => if 0 ≤ t then (3 / 2 : ℝ) else 0) (c := 3 / 2)
      (Ioi_mem_nhds ht0) (fun y hy => by simp [le_of_lt (mem_Ioi.1 hy)]) using 1
    simp [ht0.le, P]; norm_num
  hasDerivAt_I n t ht := by
    have ht0 : 0 < t := lt_of_le_of_lt (mul_T₀_nonneg n) ht.1
    convert hasDerivAt_of_eqOn (f := fun t : ℝ => if 0 ≤ t then (3 / 8 : ℝ) else 0) (c := 3 / 8)
      (Ioi_mem_nhds ht0) (fun y hy => by simp [le_of_lt (mem_Ioi.1 hy)]) using 1
    simp [ht0.le, P]; norm_num
  right_S n := (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (3 / 2 : ℝ)) _ _).congr
    (fun y hy => by simp [(mul_T₀_nonneg n).trans hy]) (by simp [mul_T₀_nonneg n])
  right_I n := (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (3 / 8 : ℝ)) _ _).congr
    (fun y hy => by simp [(mul_T₀_nonneg n).trans hy]) (by simp [mul_T₀_nonneg n])
  pulse_S n := by
    have hpos : 0 < ((n : ℝ) + 1) * T₀ := mul_pos (by positivity) T₀_pos
    refine ⟨3 / 2, tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsLT hpos) fun y hy => by simp [hy.1.le]), by simp [hpos.le]⟩
  pulse_I n := by
    have hpos : 0 < ((n : ℝ) + 1) * T₀ := mul_pos (by positivity) T₀_pos
    simp only [hpos.le, ↓reduceIte]
    exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsLT hpos) fun y hy => by simp [hy.1.le])

/-- With the whole susceptible class vaccinated at `T₀` (`p = 1`), the endemic equilibrium
`(3/2, 3/8)` until `T₀` is followed by `S = 0` and `I = (3/8) e^{-6 (t - T₀)}`: the susceptibles
jump to `0` and the infected, continuous at `T₀`, then decay at rate `σ + g = 6`. -/
theorem isSolution_vaccinateAll : P.IsSolution T₀ 1 (fun t => if t < T₀ then 3 / 2 else 0)
    (fun t => if t < T₀ then 3 / 8 else 3 / 8 * exp (-6 * (t - T₀))) where
  hasDerivAt_S n t ht := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at ht
      convert hasDerivAt_of_eqOn (f := fun t : ℝ => if t < T₀ then (3 / 2 : ℝ) else 0)
        (c := 3 / 2) (Iio_mem_nhds ht.2) (fun y hy => by simp [mem_Iio.1 hy]) using 1
      simp [ht.2, P]; norm_num
    · have hT : T₀ < t := lt_of_le_of_lt (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]) ht.1
      convert hasDerivAt_of_eqOn (f := fun t : ℝ => if t < T₀ then (3 / 2 : ℝ) else 0) (c := 0)
        (Ioi_mem_nhds hT) (fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]) using 1
      simp [not_lt.2 hT.le]
  hasDerivAt_I n t ht := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at ht
      convert hasDerivAt_of_eqOn
        (f := fun t : ℝ => if t < T₀ then (3 / 8 : ℝ) else 3 / 8 * exp (-6 * (t - T₀)))
        (c := 3 / 8) (Iio_mem_nhds ht.2) (fun y hy => by simp [mem_Iio.1 hy]) using 1
      simp [ht.2, P]; norm_num
    · have hT : T₀ < t := lt_of_le_of_lt (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]) ht.1
      have hd : HasDerivAt (fun t : ℝ => 3 / 8 * exp (-6 * (t - T₀)))
          (3 / 8 * (exp (-6 * (t - T₀)) * (-6 * 1))) t :=
        ((((hasDerivAt_id t).sub_const T₀).const_mul (-6)).exp).const_mul (3 / 8)
      convert hd.congr_of_eventuallyEq
        (f₁ := fun t : ℝ => if t < T₀ then (3 / 8 : ℝ) else 3 / 8 * exp (-6 * (t - T₀)))
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hT)
          fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]) using 1
      simp [not_lt.2 hT.le, P]; ring
  right_S n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (3 / 2 : ℝ)) _).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds T₀_pos)
          fun y hy => by simp [mem_Iio.1 hy])).continuousWithinAt
    · have hT : T₀ ≤ n * T₀ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) _ _).congr
        (fun y hy => by simp [not_lt.2 (hT.trans hy)]) (by simp [not_lt.2 hT])
  right_I n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (3 / 8 : ℝ)) _).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds T₀_pos)
          fun y hy => by simp [mem_Iio.1 hy])).continuousWithinAt
    · have hT : T₀ ≤ n * T₀ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      exact (Continuous.continuousWithinAt (by fun_prop :
          Continuous (fun t : ℝ => 3 / 8 * exp (-6 * (t - T₀))))).congr
        (fun y hy => by simp [not_lt.2 (hT.trans hy)]) (by simp [not_lt.2 hT])
  pulse_S n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨3 / 2, ?_, by simp⟩
      simp only [CharP.cast_eq_zero, zero_add, one_mul]
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [mem_Iio.1 hy])
    · have hT : T₀ < ((n : ℝ) + 1) * T₀ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      refine ⟨0, ?_, by simp [not_lt.2 hT.le]⟩
      exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hT)
          fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]))
  pulse_I n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_add, one_mul, lt_irrefl, ↓reduceIte, sub_self,
        mul_zero, exp_zero, mul_one]
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [mem_Iio.1 hy])
    · have hT : T₀ < ((n : ℝ) + 1) * T₀ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      simp only [not_lt.2 hT.le, ↓reduceIte]
      have hc : Tendsto (fun t : ℝ => 3 / 8 * exp (-6 * (t - T₀))) (𝓝 (((n : ℝ) + 1) * T₀))
          (𝓝 (3 / 8 * exp (-6 * (((n : ℝ) + 1) * T₀ - T₀)))) :=
        Continuous.tendsto (by fun_prop) _
      exact tendsto_nhdsWithin_of_tendsto_nhds (hc.congr' (Filter.eventuallyEq_of_mem
        (Ioi_mem_nhds hT) fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]))

/-- A constant `5` (neither `0` nor the carrying capacity) fails the susceptible equation. -/
example : ¬ P.IsSolution T₀ 0 (fun _ => 5) 0 := by
  intro h
  have h1 := h.hasDerivAt_S 0 (T₀ / 2) (by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith [T₀_pos], by linarith [T₀_pos]⟩)
  have := h1.unique (hasDerivAt_const _ _)
  norm_num [P] at this

/-- A constant infected class `5` without susceptibles fails the infected equation. -/
example : ¬ P.IsSolution T₀ 0 0 (fun _ => 5) := by
  intro h
  have h1 := h.hasDerivAt_I 0 (T₀ / 2) (by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith [T₀_pos], by linarith [T₀_pos]⟩)
  have := h1.unique (hasDerivAt_const _ _)
  norm_num [P] at this

/-- Moving the susceptibles of the equilibrium `3` to `7` at `t = 0` fails right continuity. -/
example : ¬ P.IsSolution T₀ 0 (fun t => if t = 0 then 7 else 3) 0 := by
  intro h
  have h1 := h.right_S 0
  simp only [CharP.cast_eq_zero, zero_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t = 0 then (7 : ℝ) else 3) (𝓝[>] 0) (𝓝 3) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [(mem_Ioi.1 hy).ne'])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- Moving the infected of the trivial solution to `7` at `t = 0` fails right continuity. -/
example : ¬ P.IsSolution T₀ 0 0 (fun t => if t = 0 then 7 else 0) := by
  intro h
  have h1 := h.right_I 0
  simp only [CharP.cast_eq_zero, zero_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t = 0 then (7 : ℝ) else 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [(mem_Ioi.1 hy).ne'])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- The equilibrium `3` without pulses fails the pulse condition when `p = 1/2`. -/
example : ¬ P.IsSolution T₀ (1 / 2) (fun _ => 3) 0 := by
  intro h
  obtain ⟨L, hL, hS⟩ := h.pulse_S 0
  have := tendsto_nhds_unique hL tendsto_const_nhds
  subst this
  norm_num at hS

/-- For `Pz`, an infected class jumping from `0` to `5` at `T₀` fails the continuity of the
infected at the pulse. -/
example : ¬ Pz.IsSolution T₀ 0 0 (fun t => if t < T₀ then 0 else 5) := by
  intro h
  have h1 := h.pulse_I 0
  simp only [CharP.cast_eq_zero, zero_add, one_mul, lt_irrefl, ↓reduceIte] at h1
  have h2 : Tendsto (fun t : ℝ => if t < T₀ then (0 : ℝ) else 5) (𝓝[<] T₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [mem_Iio.1 hy])
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- For `Pz`, infected that leave `0` just after `T₀` (equal to `0` up to `T₀` and to `5` after
it) fail right continuity at `T₀`. -/
example : ¬ Pz.IsSolution T₀ 0 0 (fun t => if t ≤ T₀ then 0 else 5) := by
  intro h
  have h1 := h.right_I 1
  simp only [Nat.cast_one, one_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t ≤ T₀ then (0 : ℝ) else 5) (𝓝[>] T₀) (𝓝 5) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

private theorem not_continuousAt_of_left {f : ℝ → ℝ} {a L : ℝ} (hL : Tendsto f (𝓝[<] a) (𝓝 L))
    (hne : L ≠ f a) : ¬ ContinuousAt f a := fun h =>
  hne (tendsto_nhds_unique hL (h.tendsto.mono_left nhdsWithin_le_nhds))

private theorem not_continuousAt_of_right {f : ℝ → ℝ} {a L : ℝ} (hL : Tendsto f (𝓝[>] a) (𝓝 L))
    (hne : L ≠ f a) : ¬ ContinuousAt f a := fun h =>
  hne (tendsto_nhds_unique hL (h.tendsto.mono_left nhdsWithin_le_nhds))

private theorem half_mem : T₀ / 2 ∈ Ioo (((0 : ℕ) : ℝ) * T₀) ((((0 : ℕ) : ℝ) + 1) * T₀) := by
  simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
  exact ⟨by linarith [T₀_pos], by linarith [T₀_pos]⟩

private theorem left_lim (c : ℝ) (d : ℝ → ℝ) :
    Tendsto (fun t : ℝ => if t < T₀ / 2 then c else d t) (𝓝[<] (T₀ / 2)) (𝓝 c) :=
  tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
    fun y hy => by simp [mem_Iio.1 hy])

private theorem right_lim (c d : ℝ) :
    Tendsto (fun t : ℝ => if t ≤ T₀ / 2 then c else d) (𝓝[>] (T₀ / 2)) (𝓝 d) :=
  tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
    fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])

/-- Susceptibles jumping from `3` to `0` at `T₀ / 2`, right-continuous there, fail the
susceptible equation: they are not differentiable at `T₀ / 2`. -/
example : ¬ P.IsSolution T₀ 0 (fun t => if t < T₀ / 2 then 3 else 0) 0 := fun h =>
  not_continuousAt_of_left (left_lim 3 fun _ => 0) (by simp)
    (h.hasDerivAt_S 0 (T₀ / 2) half_mem).continuousAt

/-- Susceptibles jumping from `3` to `0` just after `T₀ / 2`, left-continuous there, fail the
susceptible equation. -/
example : ¬ P.IsSolution T₀ 0 (fun t => if t ≤ T₀ / 2 then 3 else 0) 0 := fun h =>
  not_continuousAt_of_right (right_lim 3 0) (by simp)
    (h.hasDerivAt_S 0 (T₀ / 2) half_mem).continuousAt

/-- Infected jumping from `0` to `e^{-6t}` at `T₀ / 2`, right-continuous there, fail the infected
equation. -/
example : ¬ P.IsSolution T₀ 0 0 (fun t => if t < T₀ / 2 then 0 else exp (-6 * t)) := by
  intro h
  refine not_continuousAt_of_left (left_lim 0 fun t => exp (-6 * t)) ?_
    (h.hasDerivAt_I 0 (T₀ / 2) half_mem).continuousAt
  simpa using (exp_pos (-6 * (T₀ / 2))).ne

/-- Infected jumping from `0` to `e^{-6t}` just after `T₀ / 2`, left-continuous there, fail the
infected equation. -/
example : ¬ P.IsSolution T₀ 0 0 (fun t => if t ≤ T₀ / 2 then 0 else exp (-6 * t)) := by
  intro h
  have hr : Tendsto (fun t : ℝ => if t ≤ T₀ / 2 then (0 : ℝ) else exp (-6 * t)) (𝓝[>] (T₀ / 2))
      (𝓝 (exp (-6 * (T₀ / 2)))) :=
    ((Continuous.tendsto (f := fun t : ℝ => exp (-6 * t)) (by fun_prop) _).mono_left
      nhdsWithin_le_nhds).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])
  exact not_continuousAt_of_right hr (by simp)
    (h.hasDerivAt_I 0 (T₀ / 2) half_mem).continuousAt

/-- Along the constant state `3/2` both diagonal coefficients `A - 2 · 3/2` and
`β₀ · 3/2 - (σ + g)` vanish, so `s = 5 - 12 t`, `i = 2` (for `t ≥ 0`, extended by `0` to negative
times) solves the variational equation without vaccination. -/
theorem isLinearizedSolution_shear : P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2)
    (fun t => if 0 ≤ t then 5 - 12 * t else 0) (fun t => if 0 ≤ t then 2 else 0) where
  hasDerivAt_s n t ht := by
    have ht0 : 0 < t := lt_of_le_of_lt (mul_T₀_nonneg n) ht.1
    have hd : HasDerivAt (fun t : ℝ => 5 - 12 * t) (-12) t := by
      simpa using ((hasDerivAt_id t).const_mul 12).const_sub 5
    convert hd.congr_of_eventuallyEq (f₁ := fun t : ℝ => if 0 ≤ t then 5 - 12 * t else 0)
      (Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht0)
        fun y hy => by simp [le_of_lt (mem_Ioi.1 hy)]) using 1
    simp [ht0.le, P]; norm_num
  hasDerivAt_i n t ht := by
    have ht0 : 0 < t := lt_of_le_of_lt (mul_T₀_nonneg n) ht.1
    convert hasDerivAt_of_eqOn (f := fun t : ℝ => if 0 ≤ t then (2 : ℝ) else 0) (c := 2)
      (Ioi_mem_nhds ht0) (fun y hy => by simp [le_of_lt (mem_Ioi.1 hy)]) using 1
    simp [ht0.le, P]; norm_num
  right_s n := (Continuous.continuousWithinAt (by fun_prop :
      Continuous (fun t : ℝ => 5 - 12 * t))).congr
    (fun y hy => by simp [(mul_T₀_nonneg n).trans hy]) (by simp [mul_T₀_nonneg n])
  right_i n := (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (2 : ℝ)) _ _).congr
    (fun y hy => by simp [(mul_T₀_nonneg n).trans hy]) (by simp [mul_T₀_nonneg n])
  pulse_s n := by
    have hpos : 0 < ((n : ℝ) + 1) * T₀ := mul_pos (by positivity) T₀_pos
    refine ⟨5 - 12 * (((n : ℝ) + 1) * T₀), ?_, by simp [hpos.le]⟩
    have hc : Tendsto (fun t : ℝ => 5 - 12 * t) (𝓝[<] (((n : ℝ) + 1) * T₀))
        (𝓝 (5 - 12 * (((n : ℝ) + 1) * T₀))) :=
      ((Continuous.tendsto (by fun_prop) _).mono_left nhdsWithin_le_nhds)
    exact hc.congr' (Filter.eventuallyEq_of_mem (Ioo_mem_nhdsLT hpos)
      fun y hy => by simp [hy.1.le])
  pulse_i n := by
    have hpos : 0 < ((n : ℝ) + 1) * T₀ := mul_pos (by positivity) T₀_pos
    simp only [hpos.le, ↓reduceIte]
    exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsLT hpos) fun y hy => by simp [hy.1.le])

/-- With `p = 1`, `s = 5` until `T₀` and `s = 0` afterwards, with `i = 0`, solves the variational
equation along the constant state `3/2`. -/
theorem isLinearizedSolution_eradicated : P.IsLinearizedSolution T₀ 1 (fun _ => 3 / 2)
    (fun t => if t < T₀ then 5 else 0) 0 where
  hasDerivAt_s n t ht := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at ht
      convert hasDerivAt_of_eqOn (f := fun t : ℝ => if t < T₀ then (5 : ℝ) else 0) (c := 5)
        (Iio_mem_nhds ht.2) (fun y hy => by simp [mem_Iio.1 hy]) using 1
      simp [ht.2, P]; norm_num
    · have hT : T₀ < t := lt_of_le_of_lt (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]) ht.1
      convert hasDerivAt_of_eqOn (f := fun t : ℝ => if t < T₀ then (5 : ℝ) else 0) (c := 0)
        (Ioi_mem_nhds hT) (fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]) using 1
      simp [not_lt.2 hT.le]
  hasDerivAt_i n t _ := by simp
  right_s n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (5 : ℝ)) _).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds T₀_pos)
          fun y hy => by simp [mem_Iio.1 hy])).continuousWithinAt
    · have hT : T₀ ≤ n * T₀ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      exact (continuousWithinAt_const : ContinuousWithinAt (fun _ : ℝ => (0 : ℝ)) _ _).congr
        (fun y hy => by simp [not_lt.2 (hT.trans hy)]) (by simp [not_lt.2 hT])
  right_i n := continuousWithinAt_const
  pulse_s n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨5, ?_, by simp⟩
      simp only [CharP.cast_eq_zero, zero_add, one_mul]
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [mem_Iio.1 hy])
    · have hT : T₀ < ((n : ℝ) + 1) * T₀ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      refine ⟨0, ?_, by simp [not_lt.2 hT.le]⟩
      exact tendsto_nhdsWithin_of_tendsto_nhds (tendsto_const_nhds.congr'
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hT)
          fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]))
  pulse_i n := tendsto_const_nhds

/-- Along the state `3/2` until `T₀` and `0` afterwards (a junk value `0` at the pulse time `T₀`
itself), `s = 5 - 12 t`, `i = 2` until `T₀` and `s = (5 - 12 T₀) e^{3 (t - T₀)}`,
`i = 2 e^{-6 (t - T₀)}` afterwards solve the variational equation without vaccination. -/
theorem isLinearizedSolution_switch : P.IsLinearizedSolution T₀ 0
    (fun t => if t < T₀ then 3 / 2 else 0)
    (fun t => if t < T₀ then 5 - 12 * t else (5 - 12 * T₀) * exp (3 * (t - T₀)))
    (fun t => if t < T₀ then 2 else 2 * exp (-6 * (t - T₀))) where
  hasDerivAt_s n t ht := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at ht
      have hd : HasDerivAt (fun t : ℝ => 5 - 12 * t) (-12) t := by
        simpa using ((hasDerivAt_id t).const_mul 12).const_sub 5
      convert hd.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
          if t < T₀ then 5 - 12 * t else (5 - 12 * T₀) * exp (3 * (t - T₀)))
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds ht.2) fun y hy => by simp [mem_Iio.1 hy])
        using 1
      simp [ht.2, P]; norm_num
    · have hT : T₀ < t := lt_of_le_of_lt (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]) ht.1
      have hd : HasDerivAt (fun t : ℝ => (5 - 12 * T₀) * exp (3 * (t - T₀)))
          ((5 - 12 * T₀) * (exp (3 * (t - T₀)) * (3 * 1))) t :=
        ((((hasDerivAt_id t).sub_const T₀).const_mul 3).exp).const_mul _
      convert hd.congr_of_eventuallyEq (f₁ := fun t : ℝ =>
          if t < T₀ then 5 - 12 * t else (5 - 12 * T₀) * exp (3 * (t - T₀)))
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hT)
          fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]) using 1
      simp [not_lt.2 hT.le, P]; ring
  hasDerivAt_i n t ht := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul] at ht
      convert hasDerivAt_of_eqOn
        (f := fun t : ℝ => if t < T₀ then (2 : ℝ) else 2 * exp (-6 * (t - T₀)))
        (c := 2) (Iio_mem_nhds ht.2) (fun y hy => by simp [mem_Iio.1 hy]) using 1
      simp [ht.2, P]; norm_num
    · have hT : T₀ < t := lt_of_le_of_lt (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]) ht.1
      have hd : HasDerivAt (fun t : ℝ => 2 * exp (-6 * (t - T₀)))
          (2 * (exp (-6 * (t - T₀)) * (-6 * 1))) t :=
        ((((hasDerivAt_id t).sub_const T₀).const_mul (-6)).exp).const_mul 2
      convert hd.congr_of_eventuallyEq
        (f₁ := fun t : ℝ => if t < T₀ then (2 : ℝ) else 2 * exp (-6 * (t - T₀)))
        (Filter.eventuallyEq_of_mem (Ioi_mem_nhds hT)
          fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]) using 1
      simp [not_lt.2 hT.le, P]; ring
  right_s n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact ((Continuous.continuousAt (by fun_prop : Continuous (fun t : ℝ => 5 - 12 * t))).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds T₀_pos)
          fun y hy => by simp [mem_Iio.1 hy])).continuousWithinAt
    · have hT : T₀ ≤ n * T₀ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      exact (Continuous.continuousWithinAt (by fun_prop :
          Continuous (fun t : ℝ => (5 - 12 * T₀) * exp (3 * (t - T₀))))).congr
        (fun y hy => by simp [not_lt.2 (hT.trans hy)]) (by simp [not_lt.2 hT])
  right_i n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_mul]
      exact ((continuousAt_const : ContinuousAt (fun _ : ℝ => (2 : ℝ)) _).congr
        (Filter.eventuallyEq_of_mem (Iio_mem_nhds T₀_pos)
          fun y hy => by simp [mem_Iio.1 hy])).continuousWithinAt
    · have hT : T₀ ≤ n * T₀ := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      exact (Continuous.continuousWithinAt (by fun_prop :
          Continuous (fun t : ℝ => 2 * exp (-6 * (t - T₀))))).congr
        (fun y hy => by simp [not_lt.2 (hT.trans hy)]) (by simp [not_lt.2 hT])
  pulse_s n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · refine ⟨5 - 12 * T₀, ?_, by simp⟩
      simp only [CharP.cast_eq_zero, zero_add, one_mul]
      have hc : Tendsto (fun t : ℝ => 5 - 12 * t) (𝓝 T₀) (𝓝 (5 - 12 * T₀)) :=
        Continuous.tendsto (by fun_prop) _
      exact (hc.mono_left nhdsWithin_le_nhds).congr' (Filter.eventuallyEq_of_mem
        self_mem_nhdsWithin fun y hy => by simp [mem_Iio.1 hy])
    · have hT : T₀ < ((n : ℝ) + 1) * T₀ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      refine ⟨(5 - 12 * T₀) * exp (3 * (((n : ℝ) + 1) * T₀ - T₀)), ?_,
        by simp [not_lt.2 hT.le]⟩
      have hc : Tendsto (fun t : ℝ => (5 - 12 * T₀) * exp (3 * (t - T₀)))
          (𝓝 (((n : ℝ) + 1) * T₀)) (𝓝 ((5 - 12 * T₀) * exp (3 * (((n : ℝ) + 1) * T₀ - T₀)))) :=
        Continuous.tendsto (by fun_prop) _
      exact tendsto_nhdsWithin_of_tendsto_nhds (hc.congr' (Filter.eventuallyEq_of_mem
        (Ioi_mem_nhds hT) fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]))
  pulse_i n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [CharP.cast_eq_zero, zero_add, one_mul, lt_irrefl, ↓reduceIte, sub_self,
        mul_zero, exp_zero, mul_one]
      exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [mem_Iio.1 hy])
    · have hT : T₀ < ((n : ℝ) + 1) * T₀ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        nlinarith [T₀_pos]
      simp only [not_lt.2 hT.le, ↓reduceIte]
      have hc : Tendsto (fun t : ℝ => 2 * exp (-6 * (t - T₀))) (𝓝 (((n : ℝ) + 1) * T₀))
          (𝓝 (2 * exp (-6 * (((n : ℝ) + 1) * T₀ - T₀)))) :=
        Continuous.tendsto (by fun_prop) _
      exact tendsto_nhdsWithin_of_tendsto_nhds (hc.congr' (Filter.eventuallyEq_of_mem
        (Ioi_mem_nhds hT) fun y hy => by simp [not_lt.2 (mem_Ioi.1 hy).le]))

/-- `i` leaving `0` just after `T₀` (equal to `0` up to `T₀` and to `5` after it), with
`s = -30 (t - T₀)` after `T₀`, fails right continuity of `i` at `T₀`. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2)
    (fun t => if t ≤ T₀ then 0 else -(30 * (t - T₀))) (fun t => if t ≤ T₀ then 0 else 5) := by
  intro h
  have h1 := h.right_i 1
  simp only [Nat.cast_one, one_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t ≤ T₀ then (0 : ℝ) else 5) (𝓝[>] T₀) (𝓝 5) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- A constant `s = 5` with `i = 2` fails the susceptible variational equation. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun _ => 5) (fun _ => 2) := by
  intro h
  have h1 := h.hasDerivAt_s 0 (T₀ / 2) (by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith [T₀_pos], by linarith [T₀_pos]⟩)
  have := h1.unique (hasDerivAt_const _ _)
  norm_num [P] at this

/-- `s = -30 t - 3 t²`, `i = 5 + t` solves the susceptible variational equation along `3/2` but
not the infected one. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => -(30 * t) - 3 * t ^ 2)
    (fun t => 5 + t) := by
  intro h
  have h1 := h.hasDerivAt_i 0 (T₀ / 2) (by
    simp only [CharP.cast_eq_zero, zero_mul, zero_add, one_mul]
    exact ⟨by linarith [T₀_pos], by linarith [T₀_pos]⟩)
  have h2 : HasDerivAt (fun t : ℝ => 5 + t) 1 (T₀ / 2) := by
    simpa using (hasDerivAt_id (T₀ / 2)).const_add 5
  have := h1.unique h2
  norm_num [P] at this

/-- Moving `s = 5` to `7` at `t = 0` fails right continuity. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => if t = 0 then 7 else 5) 0 := by
  intro h
  have h1 := h.right_s 0
  simp only [CharP.cast_eq_zero, zero_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t = 0 then (7 : ℝ) else 5) (𝓝[>] 0) (𝓝 5) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [(mem_Ioi.1 hy).ne'])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- Moving `i = 0` to `7` at `t = 0` fails right continuity. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) 0 (fun t => if t = 0 then 7 else 0) := by
  intro h
  have h1 := h.right_i 0
  simp only [CharP.cast_eq_zero, zero_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t = 0 then (7 : ℝ) else 0) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [(mem_Ioi.1 hy).ne'])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- A constant `s = 5` fails the pulse condition when `p = 1/2`. -/
example : ¬ P.IsLinearizedSolution T₀ (1 / 2) (fun _ => 3 / 2) (fun _ => 5) 0 := by
  intro h
  obtain ⟨L, hL, hs⟩ := h.pulse_s 0
  have := tendsto_nhds_unique hL tendsto_const_nhds
  subst this
  norm_num at hs

/-- `i` jumping from `0` to `5` at `T₀`, with `s = -30 (t - T₀)` after `T₀`, fails the
continuity of `i` at the pulse. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2)
    (fun t => if t < T₀ then 0 else -(30 * (t - T₀))) (fun t => if t < T₀ then 0 else 5) := by
  intro h
  have h1 := h.pulse_i 0
  simp only [CharP.cast_eq_zero, zero_add, one_mul, lt_irrefl, ↓reduceIte] at h1
  have h2 : Tendsto (fun t : ℝ => if t < T₀ then (0 : ℝ) else 5) (𝓝[<] T₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [mem_Iio.1 hy])
  have := tendsto_nhds_unique h1 h2
  norm_num at this

/-- Along the constant state `3/2`, `s` jumping from `5` to `0` at `T₀ / 2` (right-continuous
there) fails the susceptible variational equation. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => if t < T₀ / 2 then 5 else 0)
    0 := fun h =>
  not_continuousAt_of_left (left_lim 5 fun _ => 0) (by simp)
    (h.hasDerivAt_s 0 (T₀ / 2) half_mem).continuousAt

/-- Along the constant state `3/2`, `s` jumping from `5` to `0` just after `T₀ / 2`
(left-continuous there) fails the susceptible variational equation. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => if t ≤ T₀ / 2 then 5 else 0)
    0 := fun h =>
  not_continuousAt_of_right (right_lim 5 0) (by simp)
    (h.hasDerivAt_s 0 (T₀ / 2) half_mem).continuousAt

/-- Along the state `0`, `i` jumping from `0` to `e^{-6t}` at `T₀ / 2` (right-continuous there)
fails the infected variational equation. -/
example : ¬ P.IsLinearizedSolution T₀ 0 0 0 (fun t => if t < T₀ / 2 then 0 else exp (-6 * t)) := by
  intro h
  refine not_continuousAt_of_left (left_lim 0 fun t => exp (-6 * t)) ?_
    (h.hasDerivAt_i 0 (T₀ / 2) half_mem).continuousAt
  simpa using (exp_pos (-6 * (T₀ / 2))).ne

/-- Along the state `0`, `i` jumping from `0` to `e^{-6t}` just after `T₀ / 2` (left-continuous
there) fails the infected variational equation. -/
example : ¬ P.IsLinearizedSolution T₀ 0 0 0 (fun t => if t ≤ T₀ / 2 then 0 else exp (-6 * t)) := by
  intro h
  have hr : Tendsto (fun t : ℝ => if t ≤ T₀ / 2 then (0 : ℝ) else exp (-6 * t)) (𝓝[>] (T₀ / 2))
      (𝓝 (exp (-6 * (T₀ / 2)))) :=
    ((Continuous.tendsto (f := fun t : ℝ => exp (-6 * t)) (by fun_prop) _).mono_left
      nhdsWithin_le_nhds).congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
        fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])
  exact not_continuousAt_of_right hr (by simp)
    (h.hasDerivAt_i 0 (T₀ / 2) half_mem).continuousAt

/-- Along the constant state `3/2`, `s = max t T₀` (constant up to `T₀`, with slope `1` after it)
with `i = 0` solves the variational equation on `(0, T₀)` but fails the equation for `s` on the
later intervals, for instance at `3 T₀ / 2`. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => max t T₀) 0 := by
  intro h
  have hT := T₀_pos
  have h1 := h.hasDerivAt_s 1 (3 * T₀ / 2) (by
    simp only [Nat.cast_one, one_mul]
    constructor <;> linarith)
  have h2 : HasDerivAt (fun t : ℝ => max t T₀) 1 (3 * T₀ / 2) :=
    (hasDerivAt_id _).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioi_mem_nhds (by linarith : T₀ < 3 * T₀ / 2)) fun y hy => max_eq_left (mem_Ioi.1 hy).le)
  have := h1.unique h2
  norm_num [P] at this

/-- Along the state `0`, `i = e^{-6 min (t, T₀)}` (decaying up to `T₀`, constant after it) with
`s = 0` solves the variational equation on `(0, T₀)` but fails the equation for `i` on the later
intervals, for instance at `3 T₀ / 2`. -/
example : ¬ P.IsLinearizedSolution T₀ 0 0 0 (fun t => exp (-6 * min t T₀)) := by
  intro h
  have hT := T₀_pos
  have h1 := h.hasDerivAt_i 1 (3 * T₀ / 2) (by
    simp only [Nat.cast_one, one_mul]
    constructor <;> linarith)
  have h2 : HasDerivAt (fun t : ℝ => exp (-6 * min t T₀)) 0 (3 * T₀ / 2) :=
    (hasDerivAt_const _ (exp (-6 * T₀))).congr_of_eventuallyEq (Filter.eventuallyEq_of_mem
      (Ioi_mem_nhds (by linarith : T₀ < 3 * T₀ / 2)) fun y hy => by
        simp [min_eq_right (mem_Ioi.1 hy).le])
  have := h1.unique h2
  norm_num [P] at this

/-- Along the constant state `3/2`, `s = 5` up to `T₀` and `0` after it, with `i = 0`, fails
right continuity of `s` at `T₀`. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2) (fun t => if t ≤ T₀ then 5 else 0) 0 := by
  intro h
  have h1 := h.right_s 1
  simp only [Nat.cast_one, one_mul] at h1
  have h2 : Tendsto (fun t : ℝ => if t ≤ T₀ then (5 : ℝ) else 0) (𝓝[>] T₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [not_le.2 (mem_Ioi.1 hy)])
  have := tendsto_nhds_unique (h1.mono Ioi_subset_Ici_self).tendsto h2
  norm_num at this

/-- Along the constant state `3/2` with `p = 1/2`, `s = 5` before `T₀` and `5/2` from `T₀` on, with
`i = 0`, satisfies the pulse at `T₀` but fails it at `2 T₀` (and at every later pulse). -/
example : ¬ P.IsLinearizedSolution T₀ (1 / 2) (fun _ => 3 / 2)
    (fun t => if t < T₀ then 5 else 5 / 2) 0 := by
  intro h
  have hT := T₀_pos
  obtain ⟨L, hL, hs⟩ := h.pulse_s 1
  simp only [Nat.cast_one] at hL hs
  have h2 : Tendsto (fun t : ℝ => if t < T₀ then (5 : ℝ) else 5 / 2) (𝓝[<] ((1 + 1) * T₀))
      (𝓝 (5 / 2)) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      (Ioo_mem_nhdsLT (by linarith : T₀ < (1 + 1) * T₀)) fun y hy => by
        simp [not_lt.2 hy.1.le])
  have := tendsto_nhds_unique hL h2
  subst this
  have h3 : ¬ (1 + 1) * T₀ < T₀ := by linarith
  simp only [h3, ↓reduceIte] at hs
  norm_num at hs

/-- Along the constant state `3/2`, `i` jumping from `0` to `5` at `2 T₀`, with
`s = -30 (t - 2 T₀)` after `2 T₀`, fails the continuity of `i` at the second pulse only. -/
example : ¬ P.IsLinearizedSolution T₀ 0 (fun _ => 3 / 2)
    (fun t => if t < 2 * T₀ then 0 else -(30 * (t - 2 * T₀)))
    (fun t => if t < 2 * T₀ then 0 else 5) := by
  intro h
  have h1 := h.pulse_i 1
  have e : ((((1 : ℕ) : ℝ) + 1) * T₀) = 2 * T₀ := by push_cast; ring
  rw [e] at h1
  simp only [lt_irrefl, ↓reduceIte] at h1
  have h2 : Tendsto (fun t : ℝ => if t < 2 * T₀ then (0 : ℝ) else 5) (𝓝[<] (2 * T₀)) (𝓝 0) :=
    tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin
      fun y hy => by simp [mem_Iio.1 hy])
  have := tendsto_nhds_unique h1 h2
  norm_num at this

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSI
