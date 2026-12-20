/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.TumorMutationalBurden
import Mathlib.Probability.Distributions.Binomial

/-! Tests for the binomial sampling error of panel-based tumor mutational burden: the hypotheses
of `binomial_sampling_error` hold for the identity under the binomial law itself, for every panel
size and every admissible burden, so the theorem is not vacuous; for a panel of at least one base
the law hypothesis already forces `τ / 10⁶ ≤ 1`, so the hypothesis `τ ≤ 10⁶` only excludes
vacuous cases; and a worked case, a `1.1` Mb panel (`1 100 000` bases) at a burden of `10`
mutations per megabase. -/

namespace DomainsTest.Biology.CancerGenomics.TumorMutationalBurden

open MeasureTheory ProbabilityTheory MathlibExt.Biology.CancerGenomics.DetectionPower
  Domains.Biology.CancerGenomics.TumorMutationalBurden
open scoped unitInterval

/-- The success probability `τ / 10⁶` as a point of `[0, 1]`, for `0 ≤ τ ≤ 10⁶`. -/
noncomputable def prob (τ : ℝ) (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 10 ^ 6) : I :=
  ⟨τ / 10 ^ 6, by positivity, (div_le_one (by positivity)).2 hτ₁⟩

/-- The identity under `Bin(n, τ / 10⁶)` has the point masses `binomPmf n (τ / 10⁶) k`. -/
theorem binomial_real_eq_binomPmf (n : ℕ) {τ : ℝ} (hτ : 0 ≤ τ) (hτ₁ : τ ≤ 10 ^ 6) (k : ℕ) :
    Bin(n, prob τ hτ hτ₁).real {j | j = k} = binomPmf n (τ / 10 ^ 6) k :=
  binomial_real_singleton n k _

/-- Every panel of `n ≥ 1` bases and every burden `0 < τ ≤ 10⁶` meet the hypotheses, with the
count `M k = k` under `Bin(n, τ / 10⁶)` and `m = n / 10⁶`. -/
example (n : ℕ) (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 10 ^ 6) :
    Var[fun k : ℕ ↦ (k : ℝ) / (n / 10 ^ 6); Bin(n, prob τ hτ.le hτ₁)] =
      τ * (1 - τ / 10 ^ 6) / (n / 10 ^ 6) :=
  (binomial_sampling_error (M := fun k ↦ k) (m := n / 10 ^ 6) measurable_id hτ hτ₁ (by positivity)
    (by field_simp) (binomial_real_eq_binomPmf n hτ.le hτ₁)).2.2.1

/-- For a panel of `n ≥ 1` bases, point masses `binomPmf n q k` of a count force `q ≤ 1`: at
`k = n - 1` the mass is `n q^(n - 1) (1 - q)`, negative for `q > 1`. -/
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {M : Ω → ℕ} {n : ℕ} (hn : 1 ≤ n) {q : ℝ}
    (hlaw : ∀ k, P.real {ω | M ω = k} = binomPmf n q k) : q ≤ 1 := by
  refine le_of_not_gt fun hq ↦ ?_
  have h0 : 0 ≤ binomPmf n q (n - 1) := hlaw (n - 1) ▸ measureReal_nonneg
  have hc : n.choose (n - 1) = n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn
    simp [add_comm]
  rw [binomPmf, hc, show n - (n - 1) = 1 by omega, pow_one] at h0
  have : 0 < (n : ℝ) * q ^ (n - 1) := by positivity
  nlinarith

/-- A `1.1` Mb panel at a true burden of `10` mutations per megabase: the estimate is unbiased,
its variance is `10 (1 - 10⁻⁵) / 1.1 = 999990 / 110000`, and its coefficient of variation is at
most `1 / √11`. -/
example :
    ∫ k, (k : ℝ) / (11 / 10) ∂Bin(1100000, prob 10 (by norm_num) (by norm_num)) = 10 ∧
      Var[fun k : ℕ ↦ (k : ℝ) / (11 / 10); Bin(1100000, prob 10 (by norm_num) (by norm_num))] =
        999990 / 110000 ∧
      √(Var[fun k : ℕ ↦ (k : ℝ) / (11 / 10);
          Bin(1100000, prob 10 (by norm_num) (by norm_num))]) / 10 ≤ 1 / √11 := by
  obtain ⟨-, hmean, hvar, -, -, hcv⟩ :=
    binomial_sampling_error (M := fun k ↦ k) (n := 1100000) (τ := 10) (m := 11 / 10) measurable_id
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (binomial_real_eq_binomPmf 1100000 (by norm_num) (by norm_num))
  exact ⟨hmean, by rw [hvar]; norm_num, hcv.trans_eq (by norm_num)⟩

end DomainsTest.Biology.CancerGenomics.TumorMutationalBurden
