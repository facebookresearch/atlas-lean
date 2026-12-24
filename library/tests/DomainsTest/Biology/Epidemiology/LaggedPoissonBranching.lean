/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Epidemiology.LaggedPoissonBranching
import Domains.Biology.PopulationGenetics.Haldane
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.Distributions.Poisson.Basic

/-!
# Tests for the growth rate and extinction of a lagged Poisson branching epidemic

* With two delays and mean numbers of new cases $\Psi_1 = 2$, $\Psi_2 = 1$, the Perron root of the
  mean matrix is $\rho = 1 + \sqrt 2 > 1$, the unique positive root of
  $2 \rho^{-1} + \rho^{-2} = 1$.
* The offspring laws of the lagged Poisson epidemic, a $\mathrm{Poisson}(\Psi_h)$ number of new
  cases together with the case itself one step older, have the offspring generating functions
  $s_{h+1} \exp(-\Psi_h (1 - s_1))$; for $\Psi = (2, 1)$, so that $R_\infty = 3 > 1$, the
  extinction probability from one new case is less than $1$ and solves $q_1 = e^{-3 (1 - q_1)}$.
-/

namespace DomainsTest.Biology.Epidemiology.LaggedPoissonBranching

open MeasureTheory ProbabilityTheory Set Domains.Biology.Epidemiology.LaggedPoissonBranching
open MathlibExt.Probability.MultitypeGaltonWatson
open scoped NNReal

/-- With $\Psi = (2, 1)$ the Perron root of the mean matrix is $1 + \sqrt 2$. -/
theorem perronRoot_two_one :
    ∃ ρ : ℝ, ρ = 1 + √2 ∧ 1 < ρ ∧ ∑ l : Fin 2, ![2, 1] l / ρ ^ (l.val + 1) = 1 := by
  obtain ⟨ρ, hρ, hsum, huniq, -, -, -⟩ :=
    laggedPoisson_perronRoot (m := 1) ![2, 1] (fun l => by fin_cases l <;> norm_num)
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 < √2 := by positivity
  have hs3 : √2 ^ 3 = 2 * √2 := by rw [pow_succ, hs]
  have hroot : ∑ l : Fin 2, ![(2 : ℝ), 1] l / (1 + √2) ^ (l.val + 1) = 1 := by
    rw [Fin.sum_univ_two]
    norm_num
    field_simp
    ring_nf
    linarith [hs, hs3]
  have heq := huniq (1 + √2) (by positivity) hroot
  refine ⟨ρ, heq.symm, ?_, hsum⟩
  rw [← heq]
  linarith

/-- The offspring laws of the lagged Poisson epidemic with two delays and $\Psi = (2, 1)$: a case
of type $1$ (new) has a $\mathrm{Poisson}(2)$ number of new cases and becomes one case of type $2$;
a case of type $2$ has a $\mathrm{Poisson}(1)$ number of new cases. -/
noncomputable def offspringEx : Fin 2 → Measure (Fin 2 → ℕ) :=
  ![(poissonMeasure 2).map fun n => ![n, 1], (poissonMeasure 1).map fun n => ![n, 0]]

instance (h : Fin 2) : IsProbabilityMeasure (offspringEx h) :=
  match h with
  | 0 => by
    simp only [offspringEx, Matrix.cons_val_zero]
    infer_instance
  | 1 => by
    simp only [offspringEx, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    infer_instance

/-- The offspring generating functions of `offspringEx` are those of the lagged Poisson epidemic
with $\Psi = (2, 1)$. -/
theorem genFun_offspringEx (s : Fin 2 → ℝ) (h : Fin 2) :
    genFun offspringEx s h = (if h = Fin.last 1 then 1 else s (h + 1)) *
      Real.exp (-(![(2 : ℝ), 1] h * (1 - s 0))) := by
  have hpgf := MathlibExt.Biology.PopulationGenetics.Haldane.pgf_poissonMeasure
  match h with
  | 0 =>
    have h1 := hpgf 2 (s 0)
    simp only [MathlibExt.Probability.pgf, id_eq] at h1
    simp only [genFun, offspringEx, Matrix.cons_val_zero]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_one]
    rw [integral_mul_const, h1]
    simp only [Fin.isValue, Fin.reduceLast, zero_ne_one, ↓reduceIte, zero_add, NNReal.coe_ofNat]
    rw [mul_comm]
    congr 2
    ring
  | 1 =>
    have h1 := hpgf 1 (s 0)
    simp only [MathlibExt.Probability.pgf, id_eq] at h1
    simp only [genFun, offspringEx, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    rw [integral_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aestronglyMeasurable]
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, pow_zero, mul_one]
    rw [h1]
    simp only [Fin.isValue, Fin.reduceLast, ↓reduceIte, one_mul, NNReal.coe_one]
    congr 1
    ring

/-- For $\Psi = (2, 1)$, so that $R_\infty = 3 > 1$, the extinction probability from one new case
is less than $1$ and solves $q_1 = e^{-3 (1 - q_1)}$. -/
theorem extinctionProb_offspringEx :
    extinctionProb offspringEx 0 < 1 ∧
      extinctionProb offspringEx 0 = Real.exp (-(3 * (1 - extinctionProb offspringEx 0))) := by
  obtain ⟨-, hq0, -, hiff, -, -⟩ := @laggedPoisson_extinctionProb 1 ![2, 1]
    (fun l => by fin_cases l <;> norm_num) offspringEx
    (fun h => inferInstanceAs (IsProbabilityMeasure (offspringEx h)))
    (fun s _ h => genFun_offspringEx s h)
  have hR : ∑ l : Fin 2, ![(2 : ℝ), 1] l = 3 := by
    rw [Fin.sum_univ_two]
    norm_num
  rw [hR] at hq0 hiff
  refine ⟨lt_of_le_of_ne ((extinctionProb_mem_Icc offspringEx).2 0) fun h => ?_, hq0⟩
  have := hiff.1 h
  norm_num at this

end DomainsTest.Biology.Epidemiology.LaggedPoissonBranching
