/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import MathlibExt.Probability.HoeffdingBounded

open scoped BigOperators

namespace ProbabilityTheory

@[expose] public section

/-- **Hoeffding lower-tail bound for Bernoulli sums.** Let $X_0, \dots, X_{n-1}$ be independent
real random variables on a probability space, each almost everywhere measurable, almost surely
equal to $0$ or $1$, and with expectation $p$, and let $\varepsilon > 0$. Then the probability
that $X_0 + \dots + X_{n-1} \le n(p - \varepsilon)$ is at most $e^{-2 \varepsilon^2 n}$.

Proves `Wanted` entry `hoeffding_binomial_lower_tail`.

Source: Griffiths JIS VOL16 Eq. `hoeff`, source lines 167-191,
`https://cs.uwaterloo.ca/journals/JIS/VOL16/Griffiths/griffiths22.tex`.
-/
theorem hoeffding_binomial_lower_tail {Ω : Type*}
    [MeasurableSpace Ω] {μ : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure μ] {n : ℕ}
    (X : Fin n → Ω → ℝ) (p ε : ℝ)
    (h_indep : ProbabilityTheory.iIndepFun X μ)
    (hmeas : ∀ i, AEMeasurable (X i) μ)
    (hBernoulli : ∀ i, ∀ᵐ ω ∂μ, X i ω = 0 ∨ X i ω = 1)
    (hexp : ∀ i, ∫ x, X i x ∂μ = p)
    (hε : 0 < ε) :
    μ.real {ω | (∑ i, X i ω) ≤ (n : ℝ) * (p - ε)} ≤
      Real.exp (-2 * ε ^ 2 * (n : ℝ)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hIcc (i : Fin n) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (0 : ℝ) 1 := by
    filter_upwards [hBernoulli i] with ω h
    rcases h with h | h <;> simp [h]
  have htail := MathlibExt.Probability.HoeffdingBounded.measureReal_avg_sub_le_neg_le
    h_indep hmeas hIcc hε.le
  rw [sub_zero, one_pow, div_one, mul_right_comm (-2 : ℝ)] at htail
  refine le_trans (MeasureTheory.measureReal_mono ?_) htail
  intro ω hω
  simp only [Set.mem_ofPred_eq, hexp, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hω ⊢
  rw [← mul_sub, one_div, ← div_eq_inv_mul, div_le_iff₀ hn']
  linarith

end

end ProbabilityTheory
