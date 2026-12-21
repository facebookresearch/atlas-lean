/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Phylogenetics.LimitingSplitProportionAldousBeta

/-!
# Tests for the limiting split proportion under Aldous's beta-splitting model

Two specializations of `tendsto_splitProportion_aldousBeta`, each using both conjuncts:

* the Yule model `β = 0`, where the root split is uniform on `1, …, n - 1` and the limit is the
  uniform law `Beta(1, 1)` with density `1`;
* the case `β = -1/2`, where the limit is the arcsine law with density
  `π⁻¹ x^(-1/2) (1 - x)^(-1/2)`.
-/

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.LimitingSplitProportionAldousBetaWanted
open scoped Nat

namespace DomainsTest.Biology.Phylogenetics.LimitingSplitProportionAldousBeta

private lemma ascPochhammer_eval_one_eq (k : ℕ) : (ascPochhammer ℝ k).eval 1 = k ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two_eq (m : ℕ) : (ascPochhammer ℝ m).eval 2 = (m + 1)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (m + 1)]
    push_cast
    ring

/-- With both parameters `1`, the beta-binomial law is uniform on `0, …, m`. -/
lemma betaBinomialPMF_one_one {m k : ℕ} (hk : k ≤ m) :
    betaBinomialPMF m 1 1 k = ((m + 1 : ℕ) : ℝ)⁻¹ := by
  have h : (m.choose k : ℝ) * k ! * (m - k)! = m ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk
  have hm : (m ! : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero m
  unfold betaBinomialPMF
  rw [show (1 : ℝ) + 1 = 2 by norm_num, ascPochhammer_eval_one_eq, ascPochhammer_eval_one_eq,
    ascPochhammer_eval_two_eq, h, Nat.factorial_succ]
  push_cast
  field_simp

/-- **Yule model** (`β = 0`): if the root split is uniform on `1, …, n - 1`, then `Lₙ / n`
converges in distribution to `Beta(1, 1)`, whose density on `(0, 1)` is `1`. -/
theorem yule_splitProportion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (L : (n : ℕ) → Ω n → ℕ) (hLmeas : ∀ n : ℕ, Measurable (L n))
    (hunif : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ,
      (P n).real ((L n) ⁻¹' {i}) = if 1 ≤ i ∧ i ≤ n - 1 then ((n - 1 : ℕ) : ℝ)⁻¹ else 0) :
    letI : IsProbabilityMeasure (betaMeasure 1 1) := isProbabilityMeasureBeta one_pos one_pos
    TendstoInDistribution (fun n ω => (L n ω : ℝ) / (n : ℝ)) atTop (fun x : ℝ => x) P
        (betaMeasure 1 1)
      ∧ ∀ x : ℝ, 0 < x → x < 1 → betaPDFReal 1 1 x = 1 := by
  have hs : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, (P n).real ((L n) ⁻¹' {i}) =
      if 1 ≤ i ∧ i ≤ n - 1 then betaBinomialPMF (n - 2) ((0 : ℝ) + 1) (0 + 1) (i - 1)
      else 0 := by
    intro n hn i
    rw [hunif n hn i]
    split_ifs with h
    · rw [zero_add, betaBinomialPMF_one_one (by omega), show n - 2 + 1 = n - 1 by omega]
    · rfl
  obtain ⟨h1, h2⟩ := tendsto_splitProportion_aldousBeta 0 (by norm_num) P L hLmeas hs
  refine ⟨?_, fun x hx0 hx1 => ?_⟩
  · convert h1 using 2 <;> norm_num
  · have h := h2 x hx0 hx1
    norm_num [Real.Gamma_two] at h
    exact h

/-- **Arcsine limit** (`β = -1/2`): the split proportion converges in distribution to
`Beta(1/2, 1/2)`, whose density on `(0, 1)` is `π⁻¹ x^(-1/2) (1 - x)^(-1/2)`. -/
theorem arcsine_splitProportion {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (L : (n : ℕ) → Ω n → ℕ) (hLmeas : ∀ n : ℕ, Measurable (L n))
    (hsplit : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ,
      (P n).real ((L n) ⁻¹' {i}) =
        if 1 ≤ i ∧ i ≤ n - 1 then betaBinomialPMF (n - 2) (1 / 2) (1 / 2) (i - 1) else 0) :
    letI : IsProbabilityMeasure (betaMeasure (1 / 2) (1 / 2)) :=
      isProbabilityMeasureBeta (by norm_num) (by norm_num)
    TendstoInDistribution (fun n ω => (L n ω : ℝ) / (n : ℝ)) atTop (fun x : ℝ => x) P
        (betaMeasure (1 / 2) (1 / 2))
      ∧ ∀ x : ℝ, 0 < x → x < 1 →
        betaPDFReal (1 / 2) (1 / 2) x = Real.pi⁻¹ * x ^ (-1 / 2 : ℝ) * (1 - x) ^ (-1 / 2 : ℝ) := by
  have e : (-1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
  have hs : ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, (P n).real ((L n) ⁻¹' {i}) =
      if 1 ≤ i ∧ i ≤ n - 1 then betaBinomialPMF (n - 2) ((-1 / 2 : ℝ) + 1) ((-1 / 2) + 1) (i - 1)
      else 0 := by
    rw [e]
    exact hsplit
  obtain ⟨h1, h2⟩ := tendsto_splitProportion_aldousBeta (-1 / 2) (by norm_num) P L hLmeas hs
  refine ⟨?_, fun x hx0 hx1 => ?_⟩
  · convert h1 using 2 <;> norm_num
  · have h := h2 x hx0 hx1
    rw [e, show 2 * (-1 / 2 : ℝ) + 2 = 1 by norm_num, Real.Gamma_one, Real.Gamma_one_half_eq,
      Real.sq_sqrt Real.pi_pos.le] at h
    rw [h]
    ring

end DomainsTest.Biology.Phylogenetics.LimitingSplitProportionAldousBeta
