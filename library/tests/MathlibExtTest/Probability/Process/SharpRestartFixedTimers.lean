/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.SharpRestartFixedTimers
import Mathlib.Probability.Distributions.Geometric
import Mathlib.Tactic

/-!
# Restart periods for lattice, mixed and bounded laws

The shifted geometric lifetime with success probability $1/2$ has exactly the positive
integer timers. The equal mixture of exponentials of rates 1 and 2 has none, although
each component has every positive timer.
For an atom at two, precisely the timers at least two preserve the law.
-/

noncomputable section

namespace MathlibExtTest.SharpRestartFixedTimers

open ProbabilityTheory ProbabilityTheory.RestartPeriod MeasureTheory Set Real Finset
open scoped ENNReal unitInterval

private def half : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
private def lattice := (geometricMeasure half).map (fun k : ℕ ↦ (k : ℝ) + 1)
private instance : IsProbabilityMeasure lattice :=
  (Measure.isProbabilityMeasure_map_iff (measurable_of_countable _).aemeasurable).2 inferInstance

private lemma low : lattice (Iic 0) = 0 := by
  rw [lattice, Measure.map_apply (measurable_of_countable _) measurableSet_Iic,
    show (fun k : ℕ ↦ (k : ℝ) + 1) ⁻¹' Iic 0 = ∅ by ext k; simp; positivity, measure_empty]

private lemma survival {t : ℝ} (ht : 0 ≤ t) : lattice.real (Ioi t) = (1 / 2 : ℝ)^⌊t⌋₊ := by
  have nz : half ≠ 0 := unitInterval.pos_iff_ne_zero.mp (show 0 < (half : ℝ) by norm_num [half])
  have pre : (fun k : ℕ ↦ (k : ℝ) + 1) ⁻¹' Iic t = (Finset.range ⌊t⌋₊ : Set ℕ) := by
    ext k; change (k : ℝ) + 1 ≤ t ↔ _
    rw [Finset.mem_coe, Finset.mem_range, ← Nat.add_one_le_iff, Nat.le_floor_iff ht]
    push_cast; rfl
  have finite_sum (n : ℕ) : ∑ k ∈ Finset.range n, (geometricMeasure half).real {k} =
      1 - (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, geometricMeasure_real_singleton nz, pow_succ]; norm_num [half]; ring
  rw [← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, measureReal_def, lattice,
    Measure.map_apply (measurable_of_countable _) measurableSet_Iic, pre, ← measureReal_def,
    ← sum_measureReal_singleton, finite_sum]; ring

example (a : ℝ) : a ∈ fixedTimers lattice ↔ ∃ n : ℕ, 0 < n ∧ a = n := by
  constructor
  · intro h; have ha := h.1
    let n := ⌊a⌋₊
    have le : (n : ℝ) ≤ a := Nat.floor_le ha.le
    have lt : a < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have eq : a = n := by
      by_contra ne; have less : (n : ℝ) < a := lt_of_le_of_ne le (Ne.symm ne)
      let u := (n : ℝ) + 1 - a
      have u0 : 0 ≤ u := sub_nonneg.mpr lt.le
      have u1 : u < 1 := by dsimp [u]; linarith
      have e := (fixed_iff_shift lattice low ha).mp h u u0
      have uf : ⌊u⌋₊ = 0 := (Nat.floor_eq_iff u0).mpr ⟨by simpa using u0, by simpa using u1⟩
      rw [show u + a = (n : ℝ) + 1 by dsimp [u]; ring, survival (by positivity), survival u0,
        survival ha.le, uf] at e
      have floor : ⌊(n : ℝ) + 1⌋₊ = n + 1 := by
        rw [Nat.floor_add_one (Nat.cast_nonneg _), Nat.floor_natCast]
      rw [floor, pow_zero, one_mul, pow_succ] at e
      have p : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
      change (1 / 2 : ℝ) ^ n * (1 / 2) = (1 / 2 : ℝ) ^ n at e; linarith
    exact ⟨n, by exact_mod_cast eq ▸ ha, eq⟩
  · rintro ⟨n, hn, rfl⟩; have H : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    apply (fixed_iff_shift lattice low H).mpr; intro t ht
    rw [survival (by positivity), survival H.le, survival ht, Nat.floor_add_natCast ht,
      Nat.floor_natCast, pow_add]

private lemma exp_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Iic 0) = 0 := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [← ofReal_cdf, cdf_expMeasure_eq hr]; norm_num

private lemma esurv {r : ℝ} (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (expMeasure r).real (Ioi t) = exp (-(r * t)) := by
  let _ := isProbabilityMeasure_expMeasure hr
  rw [survival_eq_one_sub_cdf, cdf_expMeasure_eq hr, ite_eq_left ht, sub_sub_cancel]

example {r : ℝ} (hr : 0 < r) : fixedTimers (expMeasure r) = Set.Ioi 0 := by
  let _ := isProbabilityMeasure_expMeasure hr
  have pos t (ht : 0 ≤ t) : 0 < (expMeasure r).real (Ioi t) := esurv hr ht ▸ exp_pos _
  exact (fixed_timer_classification _ (exp_zero hr) pos).1.mp ⟨r, hr, rfl⟩

private def mix := ENNReal.ofReal (1 / 2) • expMeasure 1 + ENNReal.ofReal (1 / 2) • expMeasure 2
private instance : IsProbabilityMeasure mix := by
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  constructor; norm_num [mix, add_apply, smul_apply, ← ENNReal.ofReal_add]

private lemma mix_tail {t : ℝ} (ht : 0 ≤ t) :
    mix.real (Ioi t) = (exp (-t) + exp (-(2 * t))) / 2 := by
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 1)
  let _ := isProbabilityMeasure_expMeasure (by norm_num : (0 : ℝ) < 2)
  have A := esurv (by norm_num : (0 : ℝ) < 1) ht
  have B := esurv (by norm_num : (0 : ℝ) < 2) ht
  have finite (r : ℝ) [IsProbabilityMeasure (expMeasure r)] :
      (ENNReal.ofReal (1/2) • expMeasure r) (Ioi t) ≠ ∞ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [mix, measureReal_add_apply (finite 1) (finite 2)]
  simp only [measureReal_def, smul_apply, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  change (1 / 2 : ℝ) * (expMeasure 1).real (Ioi t) + (1 / 2 : ℝ) * (expMeasure 2).real (Ioi t) = _
  rw [A, B, one_mul]; ring


example : fixedTimers mix = ∅ := by
  have supp : mix (Iic 0) = 0 := by
    simp [mix, add_apply, smul_apply, exp_zero (by norm_num : (0 : ℝ) < 1),
      exp_zero (by norm_num : (0 : ℝ) < 2)]
  apply Set.eq_empty_iff_forall_notMem.mpr; intro a ha
  have pos := ha.1
  have e := (fixed_iff_shift mix supp pos).mp ha a pos.le
  rw [mix_tail (add_nonneg pos.le pos.le), mix_tail pos.le, neg_add, exp_add,
    show -(2 * (a + a)) = -(2 * a) + -(2 * a) by ring, exp_add] at e
  have ne : exp (-a) ≠ exp (-(2 * a)) := (exp_lt_exp.mpr (by linarith : -(2 * a) < -a)).ne'
  nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]

-- Below the atom every trial fails: the entire finite-time measure vanishes.
example : restarted (Measure.dirac (2 : ℝ)) 1 = 0 := by
  have h : Measure.dirac (2 : ℝ) (Iic 1) = 0 := by
    norm_num [Measure.dirac_apply' _ measurableSet_Iic]
  ext E hE
  simp [restarted, Measure.restrict_eq_zero.mpr h]

-- At the atom completion wins the tie, so the restarted measure is proper.
example : IsProbabilityMeasure (restarted (Measure.dirac (2 : ℝ)) 2) := by
  apply (proper_iff _ _).mpr
  norm_num [Measure.dirac_apply' _ measurableSet_Iic]

private lemma atom_fixed : fixedTimers (Measure.dirac (2 : ℝ)) = Set.Ici 2 := by
  have supp : Measure.dirac (2 : ℝ) (Iic 0) = 0 := by
    norm_num [Measure.dirac_apply' _ measurableSet_Iic]
  have bound : Measure.dirac (2 : ℝ) (Ioi 2) = 0 := by simp
  ext a; constructor
  · intro h; have z := (bounded_fixed_iff _ supp ⟨2, bound⟩ h.1).mp h
    by_contra bad; have : a < 2 := lt_of_not_ge bad
    simp [Measure.dirac_apply' _ measurableSet_Ioi, this] at z
  · intro h
    apply (bounded_fixed_iff _ supp ⟨2, bound⟩ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) h)).mpr
    simp [Measure.dirac_apply' _ measurableSet_Ioi, not_lt.mpr h]


-- At unbounded support, two specified timers suffice; no assumptions on moments or density.
example (μ : Measure ℝ) [IsProbabilityMeasure μ] (supp : μ (Iic 0) = 0)
    (pos : ∀ t ≥ 0, 0 < μ.real (Set.Ioi t)) (h₁ : 1 ∈ fixedTimers μ)
    (h₂ : Real.sqrt 2 ∈ fixedTimers μ) : ∃ r > 0, μ = expMeasure r :=
  (exponential_of_irrational_ratio μ supp pos h₂ h₁ (by simpa using irrational_sqrt_two)).1

-- Without unbounded support, incommensurable fixed timers need not imply exponentiality.
example : 2 ∈ fixedTimers (Measure.dirac (2 : ℝ)) ∧
    (2 * Real.sqrt 2) ∈ fixedTimers (Measure.dirac (2 : ℝ)) ∧
      Irrational ((2 * Real.sqrt 2) / 2) := by
  rw [atom_fixed]; refine ⟨le_rfl, ?_, by simpa using irrational_sqrt_two⟩
  change 2 ≤ 2 * Real.sqrt 2
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]

end MathlibExtTest.SharpRestartFixedTimers
