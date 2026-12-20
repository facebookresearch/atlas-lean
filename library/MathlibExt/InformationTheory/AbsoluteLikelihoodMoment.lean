/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

namespace InformationTheory

open Real MeasureTheory Set
open scoped ENNReal

/-- **Relative entropy controls the absolute first moment of log likelihood.**
Suppose two laws $P$ and $Q$ share a measurable space and $P$ is absolutely continuous
relative to $Q$. Under $P$, the negative part of $L=\log(dP/dQ)$ is
integrable with expectation at most $1/e$, even if relative entropy is infinite. Whenever
$D(P\Vert Q)$ is finite, $E_P|L|\le D(P\Vert Q)+2/e$. Logarithms are natural.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §12.3, Lemma 12.10 and its proof, p. 236.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem absolute_likelihood_moment {Ω : Type*} [MeasurableSpace Ω] (P Q : Measure Ω)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (ac : P ≪ Q) :
    let n := fun x => max 0 (-llr P Q x)
    Integrable n P ∧ (∫ x, n x ∂P) ≤ 1 / exp 1 ∧
      (klDiv P Q ≠ ∞ → (∫ x, |llr P Q x| ∂P) ≤ (klDiv P Q).toReal + 2 / exp 1) := by
  intro n
  let r := fun x => (P.rnDeriv Q x).toReal
  have bound x : r x * n x ≤ 1 / exp 1 := by
    have nn : 0 ≤ r x := ENNReal.toReal_nonneg
    rcases nn.eq_or_lt with hz | hp
    · rw [← hz, zero_mul]; positivity
    change r x * max 0 (-log (r x)) ≤ _
    by_cases h : 0 ≤ -log (r x)
    · rw [max_eq_right h, le_div_iff₀ (exp_pos _)]
      have e := exp_one_mul_le_exp (x := -log (r x))
      rw [exp_neg, exp_log hp] at e
      have t := mul_le_mul_of_nonneg_right e hp.le
      rw [inv_mul_cancel₀ hp.ne'] at t; linarith only [t]
    · rw [max_eq_left (le_of_not_ge h), mul_zero]; positivity
  have non x : 0 ≤ r x * n x := mul_nonneg ENNReal.toReal_nonneg (le_max_left ..)
  have int : Integrable (fun x => r x * n x) Q := Integrable.of_bound (by
    dsimp [r,n]
    fun_prop) _ (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs,abs_of_nonneg (non x)]; exact bound x)
  have ni : Integrable n P := (integrable_toReal_rnDeriv_mul_iff ac).mp int
  have le : (∫ x, n x ∂P) ≤ 1 / exp 1 := by
    rw [← integral_toReal_rnDeriv_mul ac]
    simpa using integral_mono int (integrable_const (1/exp 1)) bound
  refine ⟨ni,le,?_⟩; intro fin
  have ident x : |llr P Q x| = llr P Q x + 2*n x := by
    dsimp only [n]
    cases le_total 0 (llr P Q x) with
    | inl h => rw [abs_of_nonneg h,max_eq_left (neg_nonpos.mpr h)]; ring
    | inr h => rw [abs_of_nonpos h,max_eq_right (neg_nonneg.mpr h)]; ring
  have li := (klDiv_ne_top_iff.mp fin).2
  simp_rw [ident]; rw [integral_add li (ni.const_mul _), integral_const_mul,
    toReal_klDiv_of_measure_eq ac (by simp)]
  apply add_le_add_right
  rw [show 2 / exp 1 = 2 * (1 / exp 1) by ring]
  exact mul_le_mul_of_nonneg_left le (by norm_num)

end InformationTheory
