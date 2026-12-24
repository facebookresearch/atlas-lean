/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.VirtualRevenueBound
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.SupportEnvelope
import Mathlib.Tactic.Linarith

/-! # Payment is at most virtual revenue with truthfulness on a carrier only

`integral_payment_le_virtualRevenue` asks for incentive compatibility at every type and every
report in `[0, ∞)`. Here the hypotheses concern only a set `S` carrying `μ` (`μ Sᶜ = 0`): no
type in `S` gains by reporting another element of `S`, every type in `S` has nonnegative truthful
utility, and `Q ∈ [0, 1]` on `S`. Reports outside `S` are not constrained and the rules off `S`
are arbitrary. `S` need not be measurable, closed or an interval.

The menu envelope `(envelopeAlloc S Q P, envelopePay S Q P)` of
`ExAnteRelaxation.SupportEnvelope` agrees with `(Q, P)` on `S` and is incentive compatible at
every type, with allocation in `[0, 1]` and nonnegative utility at `0`. The level probabilities,
hence `quantileAlloc` and `topAlloc`, depend on the allocation only `μ`-almost everywhere
(`levelProb_congr_ae`), so the bound for the envelope is the bound for `(Q, P)`:

`∫ P dμ ≤ r₀ · X₀ + ∫_{(0, 1]} R'(q) X(q) dq`   (`integral_payment_le_virtualRevenue_support`),

and, for every `M ≥ 0` with `Q ≤ M` on `S`,
`∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`
(`integral_payment_le_virtualRevenue_support_of_le`).

In both bounds `R` is the revenue curve, `r₀` is its right limit at zero, and `R'` is its
right slope. The value assigned to `R(0)` can differ from that limit.

The extension uses that types are one-dimensional: the envelope allocation off `S` is the right
derivative of the convex menu utility, and the level sets of a monotone allocation are upper
intervals.
-/

@[expose] public section

open Set MeasureTheory Filter
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (envelopeAlloc envelopePay
  isIncentiveCompatibleOn_envelope envelopeAlloc_mem truthfulUtility_envelope bddAbove_menu
  envelopeAlloc_of_mem envelopePay_of_mem)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

section Congr

variable {μ : Measure ℝ}

/-- If `μ (Iio 0) = 0` and `Q = Q'` at `μ`-almost every type, then
`levelProb μ Q u = levelProb μ Q' u` at every level `u`. -/
theorem levelProb_congr_ae (h0 : μ (Iio 0) = 0) {Q Q' : ℝ → ℝ} (h : Q =ᵐ[μ] Q') (u : ℝ) :
    levelProb μ Q u = levelProb μ Q' u := by
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0
  have hset : {t | u < Q (max t 0)} =ᵐ[μ] {t | u < Q' (max t 0)} := by
    filter_upwards [h, hpos] with t ht htpos
    rw [max_eq_left htpos]
    rw [ht]
  rw [levelProb, levelProb, measureReal_def, measureReal_def, measure_congr hset]

theorem quantileAlloc_congr_ae (h0 : μ (Iio 0) = 0) {Q Q' : ℝ → ℝ} (h : Q =ᵐ[μ] Q') :
    quantileAlloc μ Q = quantileAlloc μ Q' := by
  funext q
  simp only [quantileAlloc, levelProb_congr_ae h0 h]

theorem topAlloc_congr_ae (h0 : μ (Iio 0) = 0) {Q Q' : ℝ → ℝ} (h : Q =ᵐ[μ] Q') :
    topAlloc μ Q = topAlloc μ Q' := by
  simp only [topAlloc, levelProb_congr_ae h0 h]

/-- If `μ (Iio 0) = 0`, `0 ≤ M` and `Q ≤ M` at `μ`-almost every type, then
`topAlloc μ Q ≤ M`. -/
theorem topAlloc_le_of_ae (h0 : μ (Iio 0) = 0) {Q : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ᵐ t ∂μ, Q t ≤ M) : topAlloc μ Q ≤ M := by
  have hc : Q =ᵐ[μ] fun t => min (Q t) M := by
    filter_upwards [hM] with t ht
    rw [min_eq_left ht]
  rw [topAlloc_congr_ae h0 hc]
  exact topAlloc_le hM0 fun t _ => min_le_right _ _

end Congr

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Payment is at most virtual revenue, truthfulness on a carrier.** Let `μ` be a probability
law with `μ (Iio 0) = 0` whose curve `R` is concave on `(0, 1]`, and let `S` satisfy
`μ Sᶜ = 0`. If no type in `S` gains by reporting an element of `S`, every type in `S` has
nonnegative truthful utility, `Q ∈ [0, 1]` on `S`, and `P` is integrable under `μ`, then
`∫ P dμ ≤ r₀ · X₀ + ∫_{(0, 1]} R'(q) X(q) dq`. Incentive compatibility is required only for the
type and report pairs in `S × S`. Here `R = revenueCurve μ`, `r₀` is its right limit at zero
(not necessarily `R(0)`), and `R'` is its right slope. For each level `u ∈ (0, 1]`, write
`L(u) = μ.real {t | u < Q(max(t, 0))}`. The quantile allocation `X(q)` is the Lebesgue measure
of those levels with `L(u) > q`; `X₀` is the measure of those with `L(u) > 0`, the levels
exceeded with positive probability. -/
theorem integral_payment_le_virtualRevenue_support (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * topAlloc μ Q +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * quantileAlloc μ Q q := by
  have hae : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
  have hPe : envelopePay S Q P =ᵐ[μ] P := hae.mono fun t ht => envelopePay_of_mem hIC hQ hIR ht
  have hQe : envelopeAlloc S Q P =ᵐ[μ] Q := hae.mono fun t ht => envelopeAlloc_of_mem ht
  have h := integral_payment_le_virtualRevenue h0 hreg
    (fun b => isIncentiveCompatibleOn_envelope hIC hQ hIR 0 b)
    (fun t _ => envelopeAlloc_mem hIC hQ t)
    (by
      rw [truthfulUtility_envelope]
      exact le_csSup (bddAbove_menu hIC hQ 0) (Set.mem_insert _ _))
    (hP.congr hPe.symm)
  rwa [integral_congr_ae hPe, topAlloc_congr_ae h0 hQe, quantileAlloc_congr_ae h0 hQe] at h

/-- **At the quantile's price, truthfulness on a carrier.** Let `μ` be a probability law with
`μ (Iio 0) = 0` whose curve `R` is concave on `(0, 1]`, and let `S` satisfy `μ Sᶜ = 0`. If no type
in `S` gains by reporting an element of `S`, every type in `S` has nonnegative truthful utility,
`Q ∈ [0, 1]` on `S`, `P` is integrable under `μ`, and `0 ≤ M` with `Q ≤ M` on `S`, then
`∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`. Here `R = revenueCurve μ`,
`r₀` is its right limit at zero (not necessarily `R(0)`), and `R'` is its right slope. -/
theorem integral_payment_le_virtualRevenue_support_of_le (h0 : μ (Iio 0) = 0)
    (hreg : IsRegular μ) {S : Set ℝ} (hS : μ Sᶜ = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ s ∈ S, ∀ t ∈ S, t * Q s - P s ≤ truthfulUtility Q P t)
    (hQ : ∀ t ∈ S, Q t ∈ Icc (0 : ℝ) 1) (hIR : ∀ t ∈ S, 0 ≤ truthfulUtility Q P t)
    (hP : Integrable P μ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t ∈ S, Q t ≤ M) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * M +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) := by
  have hae : ∀ᵐ t ∂μ, t ∈ S := ae_iff.2 hS
  have hQe : envelopeAlloc S Q P =ᵐ[μ] Q := hae.mono fun t ht => envelopeAlloc_of_mem ht
  have hPe : envelopePay S Q P =ᵐ[μ] P := hae.mono fun t ht => envelopePay_of_mem hIC hQ hIR ht
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    mul_nonneg hx.1.le (quantilePrice_nonneg h0 hx.1 hx.2)
  have h := integral_payment_le_virtualRevenue_support h0 hreg hS hIC hQ hIR hP
  -- `X = Q̃ ∘ quantilePrice = Q ∘ quantilePrice` almost everywhere on `(0, 1]`
  have hX : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)),
      quantileAlloc μ Q q = Q (quantilePrice μ q) := by
    have h1 := quantileAlloc_ae_eq h0 (P := envelopePay S Q P)
      (fun b => isIncentiveCompatibleOn_envelope hIC hQ hIR 0 b)
      (fun t _ => envelopeAlloc_mem hIC hQ t)
    have hmap : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)),
        envelopeAlloc S Q P (quantilePrice μ q) = Q (quantilePrice μ q) := by
      have hG := aemeasurable_quantilePrice h0
      rw [← map_quantilePrice_restrict_Ioc h0] at hQe
      exact ae_of_ae_map hG hQe
    filter_upwards [h1, hmap] with q hq1 hq2
    rw [quantileAlloc_congr_ae h0 hQe.symm, hq1, hq2]
  have hcongr : ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * quantileAlloc μ Q q =
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) :=
    integral_congr_ae (by filter_upwards [hX] with q hq; rw [hq])
  have htop := mul_le_mul_of_nonneg_left
    (topAlloc_le_of_ae h0 hM0 (hae.mono fun t ht => hM t ht)) (limitAtZero_nonneg hreg hnn)
  linarith

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
