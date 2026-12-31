/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVariance
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.AnalyticMeanVarianceLocal

/-!
# A generating function specified only near one

A variable equally likely to be zero or two has mean and variance one. Changing the generating
function away from one should affect neither coefficient.
-/

open Filter Topology MetaMathlibExt

example {f : ℂ → ℂ} (hf : f =ᶠ[𝓝 1] fun z => (1 + z ^ 2) / 2) :
    analyticMean f = 1 ∧ analyticVariance f = 1 := by
  have hd : deriv f =ᶠ[𝓝 1] id := by
    refine hf.deriv.trans (Eventually.of_forall fun z => ?_)
    have h := ((hasDerivAt_const z (1 : ℂ)).add (hasDerivAt_pow 2 z)).div_const 2
    refine h.deriv.trans ?_
    norm_num
  unfold analyticMean analyticVariance
  rw [hf.eq_of_nhds, hd.eq_of_nhds, hd.deriv_eq, deriv_id]
  norm_num

-- Although f(1) = -2 is on the branch cut, the quotient equals one at s = 0.
example :
    let f : ℂ → ℂ := fun z => -1 - z
    let L : ℂ → ℂ := fun s => Complex.log (f (Complex.exp s) / f 1)
    L 0 = 0 ∧ HasDerivAt L (1 / 2) 0 ∧ HasDerivAt (deriv L) (1 / 4) 0 := by
  intro f L
  have hf : AnalyticAt ℂ f 1 := analyticAt_const.sub analyticAt_id
  have hd : deriv f = fun _ => -1 := deriv_const_sub_id' (-1 : ℂ)
  obtain ⟨h₀, h₁, h₂, _⟩ := analyticMean_analyticVariance_local_pgf.{0} hf (by norm_num [f])
  have hm : analyticMean f = 1 / 2 := by rw [analyticMean, hd]; norm_num [f]
  have hv : analyticVariance f = 1 / 4 := by rw [analyticVariance, hd]; norm_num [f]
  exact ⟨h₀, hm ▸ h₁, hv ▸ h₂⟩

open MeasureTheory ProbabilityTheory
open scoped ENNReal

-- The law assigns mass 1/2 to each of 0 and 2. Changing the value at zero
-- from 1/2 to 0 breaks global agreement while preserving the germ at one.
example :
    let μ : Measure ℕ := (2 : ℝ≥0∞)⁻¹ • (Measure.dirac 0 + Measure.dirac 2)
    let f : ℂ → ℂ := fun z => if z = 0 then 0 else (1 + z ^ 2) / 2
    ¬ HasSum (fun n => (μ.real {n} : ℂ) * (0 : ℂ) ^ n) (f 0) ∧
      analyticMean f = 1 ∧ analyticVariance f = 1 := by
  intro μ f
  have : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp [μ, smul_eq_mul, ENNReal.inv_two_add_inv_two]
  have hs (z : ℂ) : HasSum (fun n => (μ.real {n} : ℂ) * z ^ n) ((1 + z ^ 2) / 2) := by
    let p (n : ℕ) := (μ.real {n} : ℂ) * z ^ n
    have h : ∀ n ∉ ({0, 2} : Finset ℕ), p n = 0 := by
      intro n hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      simp [p, μ, measureReal_def, smul_eq_mul, Set.indicator, Ne.symm hn.1, Ne.symm hn.2]
    suffices (1 + z ^ 2) / 2 = ∑ n ∈ ({0, 2} : Finset ℕ), p n by
      rw [this]
      exact hasSum_sum_of_ne_finset_zero h
    norm_num [p, μ, measureReal_def, smul_eq_mul, Set.indicator]
    ring
  refine ⟨fun h => ?_, ?_⟩
  · have he := h.unique (hs 0)
    norm_num [f] at he
  have heq : f =ᶠ[𝓝 1] fun z => (1 + z ^ 2) / 2 :=
    (eventually_ne_nhds one_ne_zero).mono fun z hz => ite_eq_right hz
  have hf : AnalyticAt ℂ f 1 :=
    ((analyticAt_const.add (analyticAt_id.pow 2)).div_const (c := 2)).congr heq.symm
  have h1 : f 1 ≠ 0 := by norm_num [f]
  have hm := (analyticMean_analyticVariance_local_pgf hf h1).2.2.2 μ id measurable_id
    (by filter_upwards [heq] with z hz; rw [hz]; exact hs z)
  have avg (g : ℕ → ℝ) : ∫ n, g n ∂μ = (g 0 + g 2) / 2 := by
    have hi (n : ℕ) : Integrable g (Measure.dirac n) := integrable_dirac (by simp)
    dsimp only [μ]
    rw [integral_smul_measure, integral_add_measure (hi 0) (hi 2), integral_dirac, integral_dirac]
    simp [smul_eq_mul, div_eq_inv_mul]
  rw [integral_complex_ofReal, variance_eq_integral (measurable_of_countable _).aemeasurable] at hm
  norm_num [avg] at hm
  exact hm
