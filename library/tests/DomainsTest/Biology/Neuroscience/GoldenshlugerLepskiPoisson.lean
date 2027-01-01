/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.GoldenshlugerLepskiPoisson
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Tests of the Goldenshluger–Lepski oracle inequality and adaptive rate

The kernel is the centred box of width one, which has order two, and the intensity is a smooth
bump supported in the window `[0, 2]`. The oracle inequality is used for the two bandwidths `1` and
`1 / 2`, a proper subfamily of the grid, and the rate for the full grid with `r = 1` and `r = 2`.
-/

namespace DomainsTest.Biology.Neuroscience.GoldenshlugerLepskiPoisson

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
open WantedExt.Biology.GoldenshlugerLepskiPoissonWanted

universe u

/-! ### The box kernel -/

/-- The centred box kernel of width one. -/
private noncomputable def box : ℝ → ℝ := (Set.Icc (-(1 / 2)) (1 / 2)).indicator fun _ ↦ 1

private lemma measurable_box : Measurable box := measurable_const.indicator measurableSet_Icc

private lemma memLp_box (p : ℝ≥0∞) : MemLp box p volume :=
  memLp_indicator_const p measurableSet_Icc.nullMeasurableSet 1 (Or.inr measure_Icc_lt_top.ne)

private lemma integral_box : ∫ x, box x = 1 := by
  rw [box, integral_indicator measurableSet_Icc]
  norm_num

private lemma box_neg (x : ℝ) : box (-x) = box x := by
  have h : -x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) ↔ x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by
    simp only [Set.mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  by_cases hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)
  · rw [box, Set.indicator_of_mem hx, Set.indicator_of_mem (h.2 hx)]
  · rw [box, Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt h.1 hx)]

private lemma integral_mul_box : ∫ x, x * box x = 0 := by
  have h := integral_neg_eq_self (fun x ↦ x * box x) volume
  simp only [box_neg, neg_mul, integral_neg] at h
  linarith

private lemma integrable_abs_pow_mul_box (r : ℕ) : Integrable fun x ↦ |x| ^ r * |box x| := by
  have h : (fun x ↦ |x| ^ r * |box x|) =
      (Set.Icc (-(1 / 2) : ℝ) (1 / 2)).indicator fun x ↦ |x| ^ r := by
    ext x
    by_cases hx : x ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2)
    · rw [box, Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_one, mul_one]
    · rw [box, Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, abs_zero, mul_zero]
  rw [h]
  have hc : Continuous fun x : ℝ ↦ |x| ^ r := by fun_prop
  exact hc.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc

private lemma kernelOrder_box_one : KernelOrderAtLeast box 1 :=
  ⟨integrable_abs_pow_mul_box 1, fun j h1 h2 ↦ by omega⟩

-- The first moment vanishes, so the box has order two and not only order one.
private lemma kernelOrder_box_two : KernelOrderAtLeast box 2 := by
  refine ⟨integrable_abs_pow_mul_box 2, fun j h1 h2 ↦ ?_⟩
  obtain rfl : j = 1 := by omega
  simpa using integral_mul_box

/-! ### A smooth intensity supported in `[0, 2]` -/

/-- A smooth bump that is one on `[1 / 2, 3 / 2]` and vanishes outside `(0, 2)`. -/
private noncomputable def bump : ContDiffBump (1 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private lemma memLp_bump (p : ℝ≥0∞) : MemLp bump p volume :=
  bump.continuous.memLp_of_hasCompactSupport bump.hasCompactSupport

private lemma bump_support (x : ℝ) (hx : x ∉ Set.Icc 0 2) : bump x = 0 := by
  refine bump.zero_of_le_dist ?_
  change 1 ≤ dist x 1
  rw [Real.dist_eq, le_abs]
  by_contra h
  simp only [not_or, not_le] at h
  exact hx ⟨by linarith, by linarith⟩

private lemma contDiff_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (r : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv r f) := by
  rw [iteratedDeriv_eq_iterate]
  exact hf.iterate_deriv r

private lemma hasCompactSupport_iteratedDeriv {f : ℝ → ℝ} (hf : HasCompactSupport f) (r : ℕ) :
    HasCompactSupport (iteratedDeriv r f) := by
  induction r with
  | zero => simpa using hf
  | succ r ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv

private lemma integral_mul_deriv {f φ : ℝ → ℝ} (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f)
    (hfc : HasCompactSupport f) (hφ : ContDiff ℝ (↑(⊤ : ℕ∞)) φ) :
    ∫ x, f x * deriv φ x = -∫ x, deriv f x * φ x := by
  have hf' : Continuous (deriv f) := hf.continuous_deriv (by simp)
  have hφ' : Continuous (deriv φ) := hφ.continuous_deriv (by simp)
  refine integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ ↦ (hf.differentiable (by simp) x).hasDerivAt)
    (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt) ?_ ?_ ?_
  · exact (hf.continuous.mul hφ').integrable_of_hasCompactSupport hfc.mul_right
  · exact (hf'.mul hφ.continuous).integrable_of_hasCompactSupport hfc.deriv.mul_right
  · exact (hf.continuous.mul hφ.continuous).integrable_of_hasCompactSupport hfc.mul_right

private lemma hasL2Derivative_bump (r : ℕ) : HasL2Derivative bump r := by
  have hb := contDiff_iteratedDeriv (bump.contDiff (n := (↑(⊤ : ℕ∞)))) r
  have hbc := hasCompactSupport_iteratedDeriv bump.hasCompactSupport r
  refine ⟨iteratedDeriv r bump, hb.continuous.memLp_of_hasCompactSupport hbc, ?_⟩
  clear hb hbc
  induction r with
  | zero => simp
  | succ r ih =>
    intro φ hφ hφc
    have hφ' : ContDiff ℝ (↑(⊤ : ℕ∞)) (deriv φ) := (contDiff_infty_iff_deriv.1 hφ).2
    rw [iteratedDeriv_succ', ih _ hφ' hφc.deriv,
      integral_mul_deriv (contDiff_iteratedDeriv bump.contDiff r)
        (hasCompactSupport_iteratedDeriv bump.hasCompactSupport r) hφ, iteratedDeriv_succ, pow_succ]
    ring

/-! ### The oracle inequality on a proper subfamily -/

private lemma pair_subset_grid {n : ℕ} (hn : 2 ≤ n) :
    ({1, 1 / 2} : Finset ℝ) ⊆ reciprocalGrid 1 n := by
  intro h hh
  rw [reciprocalGrid, one_mul, Nat.floor_natCast]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hh
  rcases hh with rfl | rfl
  · exact Finset.mem_image.2 ⟨1, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩, by norm_num⟩
  · exact Finset.mem_image.2 ⟨2, Finset.mem_Icc.2 ⟨by norm_num, hn⟩, by norm_num⟩

-- With at least three observations the grid also has the bandwidth `1 / 3`: the family is proper.
example : (1 / 3 : ℝ) ∈ reciprocalGrid 1 3 ∧ (1 / 3 : ℝ) ∉ ({1, 1 / 2} : Finset ℝ) := by
  refine ⟨?_, by norm_num⟩
  rw [reciprocalGrid, one_mul, Nat.floor_natCast]
  exact Finset.mem_image.2 ⟨3, by simp, by norm_num⟩

private lemma oracle_pair : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n →
    UniformRiskBound.{u} box bump 2 1 n {1, 1 / 2}
      (c₁ * sInf {a | ∃ h ∈ ({1, 1 / 2} : Finset ℝ), a = oracleValue box bump n h} + c₂ / n) := by
  obtain ⟨C₁, C₂, h⟩ := gl_oracle_inequality_and_adaptive_rate.{u, u}
  obtain ⟨h1, h2, h3, -⟩ := h box 1 one_pos measurable_box (memLp_box 1) (memLp_box 2)
    integral_box 1 bump 2 one_pos two_pos (memLp_bump 1) (memLp_bump ∞)
    (ae_of_all _ fun x ↦ bump.nonneg) (ae_of_all _ bump_support)
  exact ⟨_, _, h1, h2, fun n hn ↦ h3 n (by omega) _ (by simp) (pair_subset_grid hn)⟩

-- The risk is bounded by the oracle value at either of the two bandwidths, not only at the best.
example : ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, 2 ≤ n → ∀ h ∈ ({1, 1 / 2} : Finset ℝ),
    UniformRiskBound.{u} box bump 2 1 n {1, 1 / 2} (c₁ * oracleValue box bump n h + c₂ / n) := by
  obtain ⟨c₁, c₂, h1, h2, h3⟩ := oracle_pair
  refine ⟨c₁, c₂, h1, h2, fun n hn h hh Ω _ P _ clock count spike hobs ↦ ?_⟩
  obtain ⟨h4, h5⟩ := h3 n hn Ω P clock count spike hobs
  refine ⟨h4, fun hhat hsel ↦ (h5 hhat hsel).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  have h6 : sInf {a | ∃ h ∈ ({1, 1 / 2} : Finset ℝ), a = oracleValue box bump n h} ≤
      oracleValue box bump n h := by
    refine csInf_le (Set.Finite.bddBelow ?_) ⟨h, hh, rfl⟩
    refine (({1, 1 / 2} : Finset ℝ).finite_toSet.image (oracleValue box bump n)).subset ?_
    rintro _ ⟨h', hh', rfl⟩
    exact ⟨h', hh', rfl⟩
  gcongr

-- For every law of the observations a selector exists, and every selector has finite risk.
example {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {clock : Fin 4 → ℝ≥0 → Ω → ℕ} {count : Fin 4 → Ω → ℕ} {spike : Fin 4 → ℕ → Ω → ℝ}
    (hobs : PoissonObservations P 4 bump 2 clock count spike) :
    (∃ hhat, IsGLSelector P box 1 {1, 1 / 2} count spike hhat) ∧
      ∀ hhat, IsGLSelector P box 1 {1, 1 / 2} count spike hhat →
        glRisk P box bump count spike hhat < ∞ := by
  obtain ⟨c₁, c₂, -, -, h⟩ := oracle_pair
  obtain ⟨h1, h2⟩ := h 4 (by norm_num) Ω P clock count spike hobs
  exact ⟨h1, fun hhat hsel ↦ (h2 hhat hsel).trans_lt ENNReal.ofReal_lt_top⟩

/-! ### The adaptive rate on the full grid -/

-- The same selector attains both rates: its definition does not involve the smoothness `r`.
example : ∃ c c' : ℝ, 0 < c ∧ 0 < c' ∧ ∀ n : ℕ, 0 < n →
    UniformRiskBound.{u} box bump 2 1 n (reciprocalGrid 1 n) (c * (n : ℝ) ^ (-(2 / 3) : ℝ)) ∧
      UniformRiskBound.{u} box bump 2 1 n (reciprocalGrid 1 n) (c' * (n : ℝ) ^ (-(4 / 5) : ℝ)) := by
  obtain ⟨C₁, C₂, h⟩ := gl_oracle_inequality_and_adaptive_rate.{u, u}
  obtain ⟨-, -, -, h1⟩ := h box 1 one_pos measurable_box (memLp_box 1) (memLp_box 2)
    integral_box 1 bump 2 one_pos two_pos (memLp_bump 1) (memLp_bump ∞)
    (ae_of_all _ fun x ↦ bump.nonneg) (ae_of_all _ bump_support)
  obtain ⟨c, hc, h2⟩ := h1 1 one_pos kernelOrder_box_one (hasL2Derivative_bump 1)
  obtain ⟨c', hc', h3⟩ := h1 2 two_pos kernelOrder_box_two (hasL2Derivative_bump 2)
  have hgrid : ∀ n : ℕ, 0 < n → (reciprocalGrid 1 n).Nonempty := fun n hn ↦ by
    rw [reciprocalGrid, one_mul, Nat.floor_natCast]
    exact (Finset.nonempty_Icc.2 hn).image _
  refine ⟨c, c', hc, hc', fun n hn ↦ ⟨?_, ?_⟩⟩
  · convert h2 n hn (hgrid n hn) using 2
    rw [Real.rpow_eq_pow]
    norm_num
  · convert h3 n hn (hgrid n hn) using 2
    rw [Real.rpow_eq_pow]
    norm_num

-- The grid can be empty for small samples, which is why the rate assumes that it is not.
example : reciprocalGrid (1 / 2) 1 = ∅ := by
  have h : ⌊(1 / 2 : ℝ) * (1 : ℕ)⌋₊ = 0 := Nat.floor_eq_zero.2 (by norm_num)
  rw [reciprocalGrid, h]
  rfl

end DomainsTest.Biology.Neuroscience.GoldenshlugerLepskiPoisson
