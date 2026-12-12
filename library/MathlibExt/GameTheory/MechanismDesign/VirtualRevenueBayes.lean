/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueSupport

/-! # Payment is at most virtual revenue with truthfulness at almost every type

`integral_payment_le_virtualRevenue_ae` takes Bayesian incentive compatibility in the form
"for `μ`-almost every true type `t`, truthful reporting is at least as good as every report
`s ≥ 0`": every nonnegative report counts, including reports off the support of `μ` and reports
that are themselves null types. Individual rationality, `Q t ∈ [0, 1]` and the cap `Q t ≤ M` are
also required only at almost every true type. A null type may still be a legal report. The
set of good types is then a carrier `S` (`μ Sᶜ = 0`), and
`integral_payment_le_virtualRevenue_support_of_le` applies; that theorem needs truthfulness only
for type and report pairs in `S × S`, so the hypothesis here is the stronger one. The matching
test shows the gap: a mechanism truthful on the carrier pair `(3, 3)` of the point mass at `3`
fails the every-report hypothesis.

The weaker form "for almost every pair `(s, t)`" does not reduce to this one by Fubini: a set
null for the product law need not avoid `S × S` for any carrier `S`. For the uniform law, the
pairs with rational nonzero difference are product-null, yet every carrier contains such a pair
(Steinhaus' theorem; this remark is not formalized). So that argument does not produce a carrier
on which truthfulness holds pointwise, and that form is not covered here.

The hypotheses are on the single-agent interim pair `(Q, P)`. Measurability of the set of good
types is not needed: a carrier only has to have a null complement.

## References

* R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, §2 and the
  proof of Lemma 3, equation (4.12). The equation gives the seller's expected utility with
  independent positive continuous densities on finite intervals. With private values and zero
  value to the seller for keeping the item, it expresses expected payments as expected virtual
  surplus minus the lowest types' interim utilities. It does not state the bound here for laws
  with atoms or unbounded support.
-/

@[expose] public section

open Set MeasureTheory Filter
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Payment is at most virtual revenue, truthfulness at almost every type.** Let `μ` be a
probability law with `μ (Iio 0) = 0` whose revenue curve `R = revenueCurve μ`,
`R q = q · quantilePrice μ q`, is concave on `(0, 1]`. Suppose that at `μ`-almost every true type
`t` truthful reporting is at least as good as every report `s ≥ 0` (reports off the support
included), the truthful utility is nonnegative and `Q t ∈ [0, 1]`; that `P` is integrable under
`μ`; and that the allocation cap `M ≥ 0` satisfies `Q t ≤ M` at almost every type `t`. Then
`∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`.
Here `r₀ = limitAtZero R`, which under these hypotheses is the right limit of `R` at zero
(`tendsto_limitAtZero`), not the assigned value `R 0 = 0`, and `R' = rightSlope R` is the right
slope of `R`. The every-report condition includes deviations to nonnegative reports in a null
set; comparing only reports within the full-measure carrier is weaker.

Source: R. B. Myerson, "Optimal auction design", *Math. Oper. Res.* 6(1) (1981), 58–73, proof of
Lemma 3, equation (4.12). This is the seller's expected-utility formula with the continuous
densities of §2; the private-values case with zero seller value motivates the payment bound.
The paper does not state this bound for raw-regular laws with atoms or unbounded support. -/
theorem integral_payment_le_virtualRevenue_ae (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {Q P : ℝ → ℝ}
    (hIC : ∀ᵐ t ∂μ, ∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ᵐ t ∂μ, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ᵐ t ∂μ, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ t ∂μ, Q t ≤ M) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * M +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) := by
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0
  set S : Set ℝ := {t | 0 ≤ t ∧ (∀ s, 0 ≤ s → t * Q s - P s ≤ truthfulUtility Q P t) ∧
    Q t ∈ Icc (0 : ℝ) 1 ∧ 0 ≤ truthfulUtility Q P t ∧ Q t ≤ M} with hSdef
  have hS : μ Sᶜ = 0 := by
    have : ∀ᵐ t ∂μ, t ∈ S := by
      filter_upwards [hpos, hIC, hQ, hIR, hM] with t h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    exact ae_iff.1 this
  exact integral_payment_le_virtualRevenue_support_of_le h0 hreg hS
    (fun s hs t ht => ht.2.1 s hs.1) (fun t ht => ht.2.2.1) (fun t ht => ht.2.2.2.1) hP hM0
    (fun t ht => ht.2.2.2.2)

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
