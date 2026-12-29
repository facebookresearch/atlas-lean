/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.RightSlopeIntegral
public import MathlibExt.GameTheory.MechanismDesign.SingleSamplePricing
public import MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation.GeneralLaw
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Payment is at most virtual revenue in quantile space (single agent)

A bidder's value has a probability law `μ` with `μ (Iio 0) = 0`, regular in the raw sense: the
price-posting curve `R = revenueCurve μ`, `R q = q · quantilePrice μ q`, is concave on `(0, 1]`
(`IsRegular μ`). Atoms, unbounded support and infinite mean are allowed. This is the
revenue-quantile curve `r(q) = q · F⁻¹(1 - q)` of Jin, Lu, Tang and Xiao (§2.1 of
arXiv:1804.00480v2), who define it for laws with a density and note that regularity is
equivalent to its concavity; here concavity is imposed on an arbitrary law. A single-parameter
mechanism `(Q, P)` is incentive compatible at every type and every report in `[0, ∞)`
(`∀ b, IsIncentiveCompatibleOn Q P 0 b`), allocates `Q t ∈ [0, 1]` for `t ≥ 0`, gives type `0` a
nonnegative truthful utility, and has a payment integrable under `μ`. Then

`∫ P dμ ≤ r₀ · X₀ + ∫_{q ∈ (0, 1]} R'(q) X(q) dq`   (`integral_payment_le_virtualRevenue`),

where `R' = rightSlope R` is the right derivative, `r₀ = limitAtZero R` (a number defined from
`R`; under these hypotheses it is the limit of `R` at `0+`, `tendsto_limitAtZero`), `X q` is the
Lebesgue measure of the allocation levels `u ∈ (0, 1]` whose upper level set has probability more
than `q` (`quantileAlloc`), and `X₀` that of the levels whose upper level set has positive
probability (`topAlloc`). These three quantities are defined for every measure and every
allocation, as a real mass (`levelProb`) and Lebesgue masses of levels in `(0, 1]`; under the
hypotheses of the theorem they are probabilities and the allocation in quantile space.
The right side bounds the expected payment of this mechanism; no optimal mechanism or optimal
revenue is defined here.

`integral_payment_le_virtualRevenue_of_le` restates the bound at the quantile's price:
`X = Q ∘ quantilePrice μ` almost everywhere on `(0, 1]` (`quantileAlloc_ae_eq`, from
`map_quantilePrice_restrict_Ioc`: the price of a uniform quantile has law `μ`), and `X₀ ≤ M` for
every `M` with `Q t ≤ M` for all `t ≥ 0` (`topAlloc_le`, which needs `0 ≤ M`; here
`M ≥ Q 0 ≥ 0`), so `∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`.

## Scope of the mechanism hypotheses

`(Q, P)` is a single-agent pair of functions of the report. In a multi-bidder auction they are
the bidder's interim allocation and payment, and the hypotheses must be checked for those
interim rules: incentive compatibility at every type and every report in `[0, ∞)` (reports off
the support of `μ` included), and integrability of `P` under `μ`. Whether the interim payment is
a genuine expectation at every report (integrability of the report slices) is a property of the
multi-bidder construction, not of this statement. Passing from incentive compatibility at
`μ`-almost every type to every type in `[0, ∞)` is a separate step, not done here.

## Proof

The proof uses the payment formula of incentive compatibility, `(hIC t).payment_formula`:
`P t = t Q t - ∫_0^t Q - U 0` at each type `t ≥ 0`, where `U 0` is the truthful utility of
type `0`. It does not assume an expected virtual-revenue identity or construct an optimal
mechanism. With `U 0 ≥ 0`, the formula bounds the payment by the envelope `t Q t - ∫_0^t Q`,
pointwise at every `t ≥ 0`, hence `μ`-almost everywhere; the envelope is a mixture over
levels `u` of posted prices at the level cutoffs (`ExAnteRelaxation.envelope_eq_integral_cutoff`).
By Tonelli the envelope revenue is `∫_u c u · q u du`, where `q u = μ {t | u < Q t}`. At cutoff
`c u` the acceptance probability is at least `q u`, so `c u q u ≤ R (q u)`. This compares price
times quantile, not necessarily the whole receipt at that price.
Then `R s = r₀ + ∫_0^s R'` for `s ∈ (0, 1)` and
`R 1 ≤ r₀ + ∫_0^1 R'` (`RightSlopeIntegral`), and Fubini exchanges `u` and `q`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open MathlibExt.GameTheory.MechanismDesign.SingleParameter
open MathlibExt.GameTheory.MechanismDesign.RevenueCurveLaw (rightSlope)
open MathlibExt.GameTheory.MechanismDesign.ExAnteRelaxation (cutoff cutoffE cutoffE_le
  cutoff_le cutoff_nonneg monotone_cutoffE envelope_eq_integral_cutoff)

namespace MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

/-- **Mass of an upper level set.** `levelProb μ Q u = μ.real {t | u < Q (max t 0)}`, with `Q`
extended to negative types by `t ↦ Q (max t 0)`. It is the real number `(μ S).toReal` for this set
`S`, so it is `0` when `μ S = ∞`. When `μ` is a probability law and `S` is measurable (for
instance when `Q` is monotone on `[0, ∞)`), it is the probability that the allocation exceeds the
level `u`. For other measures it is a mass, not a probability: for `μ = 2 δ₀`, `Q ≡ 1` and
`u = 1/2` it is `2`. -/
noncomputable def levelProb (μ : Measure ℝ) (Q : ℝ → ℝ) (u : ℝ) : ℝ :=
  μ.real {t | u < Q (max t 0)}

/-- **Allocation at quantile `q`.** The Lebesgue measure of the levels `u ∈ (0, 1]` with
`q < levelProb μ Q u`, defined for every measure and every `Q`. Only levels in `(0, 1]` are
counted, so it lies in `[0, 1]`; it is not the rearrangement of an arbitrary allocation: for the
probability law `δ₀` and `Q ≡ 2` it is `1`, not `2`, at every `q ∈ (0, 1)`. For a probability law
on `[0, ∞)` and a mechanism incentive compatible at every type and report in `[0, ∞)` with
`Q ∈ [0, 1]` there, it is `Q (quantilePrice μ q)` at almost every `q ∈ (0, 1]`; that allocation
is nonincreasing on `(0, 1]` (`quantileAlloc_ae_eq`); this is the allocation in quantile space. -/
noncomputable def quantileAlloc (μ : Measure ℝ) (Q : ℝ → ℝ) (q : ℝ) : ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).real {u | q < levelProb μ Q u}

/-- **Levels with positive real-valued mass.** The Lebesgue measure of the levels `u ∈ (0, 1]` with
`0 < levelProb μ Q u`, defined for every measure and every `Q`; it lies in `[0, 1]`. A level of
infinite mass does not count, since its real-valued mass is zero. For a probability law and
measurable upper level sets, it measures the levels attained with positive probability. It is at
most every
`M ≥ 0` with `Q ≤ M` on `[0, ∞)` (`topAlloc_le`). -/
noncomputable def topAlloc (μ : Measure ℝ) (Q : ℝ → ℝ) : ℝ :=
  (volume.restrict (Ioc (0 : ℝ) 1)).real {u | 0 < levelProb μ Q u}

section Curve

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

private theorem revenueCurve_nonneg_of (h0 : μ (Iio 0) = 0) {q : ℝ}
    (hq : q ∈ Icc (0 : ℝ) 1) : 0 ≤ revenueCurve μ q := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h, revenueCurve, zero_mul]
  · exact mul_nonneg hq.1 (quantilePrice_nonneg h0 h hq.2)

/-- If the price `c` is accepted with probability at least `q ∈ [0, 1]`, then `c q ≤ R q`. This
bounds `c` times the quantile `q`, not the posted-price revenue `c · Pr[V ≥ c]`, which can exceed
`R q` when `Pr[V ≥ c] > q`. -/
theorem mul_le_revenueCurve {c q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) (hcq : q ≤ acceptProb μ c) :
    c * q ≤ revenueCurve μ q := by
  rcases eq_or_lt_of_le hq.1 with h | h
  · rw [← h, mul_zero, revenueCurve, zero_mul]
  · rw [revenueCurve, mul_comm c]
    exact mul_le_mul_of_nonneg_left (le_csSup (bddAbove_setOf_le_acceptProb h) hcq) hq.1

/-- For a regular probability law on `[0, ∞)` and `s ∈ [0, 1]`,
`R s ≤ r₀ · 1[0 < s] + ∫_0^s R'`. Both sides are `0` at `s = 0`, and they are equal for
`0 < s < 1` (`eq_limitAtZero_add_integral`). At `s = 1` the statement is the inequality
`le_limitAtZero_add_integral_one`, which holds for every curve that is concave and nonnegative on
`(0, 1]`. The strict example for a general concave curve does not assert a drop for the raw
revenue curve of a value law. -/
theorem revenueCurve_le_representation (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    revenueCurve μ s ≤ limitAtZero (revenueCurve μ) * (if 0 < s then 1 else 0) +
      ∫ q in (0 : ℝ)..s, rightSlope (revenueCurve μ) q := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of h0 (Ioc_subset_Icc_self hx)
  rcases eq_or_lt_of_le hs.1 with h | h
  · rw [← h]; simp [revenueCurve]
  simp only [h, ↓reduceIte, mul_one]
  rcases eq_or_lt_of_le hs.2 with h1 | h1
  · rw [h1]; exact le_limitAtZero_add_integral_one hreg hnn
  · exact (eq_limitAtZero_add_integral hreg hnn h h1).le

end Curve

/-- For every `f` and `s ∈ [0, 1]`, `∫_0^s f = ∫_{(0, 1]} 1[q < s] f q dq`. -/
theorem integral_rightSlope_eq_setIntegral {f : ℝ → ℝ} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∫ q in (0 : ℝ)..s, f q = ∫ q in Ioc (0 : ℝ) 1, (if q < s then f q else 0) := by
  have hset : Ioc (0 : ℝ) 1 ∩ Iio s = Ioo 0 s := by
    ext q
    simp only [mem_inter_iff, mem_Ioc, mem_Iio, mem_Ioo]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by linarith [hs.2]⟩, h2⟩
  have hind : (fun q => if q < s then f q else 0) = (Iio s).indicator f := by
    funext q; simp [Set.indicator, mem_Iio]
  rw [hind, setIntegral_indicator measurableSet_Iio, hset, intervalIntegral.integral_of_le hs.1,
    integral_Ioc_eq_integral_Ioo]

/-- **Payment is at most virtual revenue (single agent, quantile space).** Let `μ` be a
probability law with `μ (Iio 0) = 0` whose curve `R = revenueCurve μ` is concave on `(0, 1]`, and
let `(Q, P)` be incentive compatible at every type and every report in `[0, ∞)`, with
`Q t ∈ [0, 1]` for `t ≥ 0`, nonnegative truthful utility at type `0`, and `P` integrable under
`μ`. Then `∫ P dμ ≤ r₀ · X₀ + ∫_{(0, 1]} R'(q) X(q) dq`, where `r₀ = limitAtZero R`,
`R' = rightSlope R`, `X = quantileAlloc μ Q` and `X₀ = topAlloc μ Q`. The endpoint term `r₀ X₀`
cannot be dropped in general. -/
theorem integral_payment_le_virtualRevenue {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ) {Q P : ℝ → ℝ}
    (hIC : ∀ b, IsIncentiveCompatibleOn Q P 0 b) (hQ : ∀ t, 0 ≤ t → Q t ∈ Icc (0 : ℝ) 1)
    (hU : 0 ≤ truthfulUtility Q P 0) (hP : Integrable P μ) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * topAlloc μ Q +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * quantileAlloc μ Q q := by
  set R := revenueCurve μ with hRdef
  set r0 := limitAtZero R with hr0
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ R x := fun x hx =>
    revenueCurve_nonneg_of h0 (Ioc_subset_Icc_self hx)
  have hr'i : IntegrableOn (rightSlope R) (Ioc 0 1) := integrableOn_rightSlope hreg hnn
  have hr'm : Measurable (rightSlope R) := measurable_derivWithin_Ioi R
  -- the monotone extension of `Q` to the whole line
  set Qt : ℝ → ℝ := fun t => Q (max t 0) with hQt
  have hQmono : MonotoneOn Q (Ici 0) := fun s hs t ht hst =>
    (hIC (max s t)).allocation_monotoneOn ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩ hst
  have hQm : Monotone Qt := fun s t hst =>
    hQmono (show (0 : ℝ) ≤ max s 0 from le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)
  have hQt01 : ∀ t, Qt t ∈ Icc (0 : ℝ) 1 := fun t => hQ _ (le_max_right _ _)
  have hQeq : ∀ t, 0 ≤ t → Q t = Qt t := fun t ht => by simp [hQt, max_eq_left ht]
  have hpos : ∀ᵐ t ∂μ, 0 ≤ t := by
    rw [ae_iff]
    have : {a : ℝ | ¬ 0 ≤ a} = Iio 0 := by ext; simp
    rw [this]; exact h0
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have : IsProbabilityMeasure ν := ⟨by
    rw [hν, Measure.restrict_apply MeasurableSet.univ, univ_inter, Real.volume_Ioc]; simp⟩
  -- level probabilities
  set qf : ℝ → ℝ := levelProb μ Q with hqf
  have hqf' : ∀ u, qf u = μ.real {t | u < Qt t} := fun u => rfl
  have hlevm : ∀ u, MeasurableSet {t | u < Qt t} := fun u =>
    measurableSet_lt measurable_const hQm.measurable
  have hqf01 : ∀ u, qf u ∈ Icc (0 : ℝ) 1 := fun u => ⟨measureReal_nonneg, measureReal_le_one⟩
  have hqfm : Measurable qf := by
    have : Antitone qf := fun u u' huu' => measureReal_mono fun t ht =>
      lt_of_le_of_lt huu' ht
    exact this.measurable
  -- each level is a posted price accepted with probability at least its level probability
  have hcq : ∀ u, cutoff Qt u * qf u ≤ R (qf u) := by
    intro u
    by_cases hne : cutoffE Qt u = ⊤
    · have hempty : {t | u < Qt t} = ∅ := by
        ext t
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        by_contra h
        push Not at h
        exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (cutoffE_le (le_max_right t 0)
          (show u < Qt (max t 0) by simpa [hQt] using h)) hne
      rw [hqf' u, hempty, measureReal_empty, mul_zero]
      exact revenueCurve_nonneg_of h0 ⟨le_rfl, zero_le_one⟩
    · refine mul_le_revenueCurve (hqf01 u) ?_
      have hsub : {t | u < Qt t} ⊆ Ici (cutoff Qt u) ∪ Iio 0 := by
        intro t ht
        by_cases ht0 : 0 ≤ t
        · exact Or.inl (cutoff_le ht0 ht)
        · exact Or.inr (not_le.1 ht0)
      calc qf u ≤ μ.real (Ici (cutoff Qt u) ∪ Iio 0) := measureReal_mono hsub
        _ ≤ μ.real (Ici (cutoff Qt u)) + μ.real (Iio 0) := measureReal_union_le _ _
        _ = acceptProb μ (cutoff Qt u) := by
          have : μ.real (Iio 0) = 0 := by simp [measureReal_def, h0]
          rw [this, add_zero, acceptProb]
  -- the Fubini kernel `(u, q) ↦ 1[q < q u] R'(q)`
  set K : ℝ → ℝ → ℝ := fun u q => if q < qf u then rightSlope R q else 0 with hK
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite (measurableSet_lt measurable_snd (hqfm.comp measurable_fst))
      (hr'm.comp measurable_snd) measurable_const
  have hKi : Integrable (Function.uncurry K) (ν.prod ν) := by
    refine (hr'i.comp_snd ν).mono hKm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp only [Function.uncurry, hK]
    split_ifs
    · exact le_rfl
    · simp
  have hKF : ∀ u, ∫ q, K u q ∂ν = ∫ q in (0 : ℝ)..qf u, rightSlope R q := fun u =>
    (integral_rightSlope_eq_setIntegral (hqf01 u)).symm
  -- the majorant `H u = r₀ 1[q u > 0] + ∫_0^{q u} R'`
  set ind : ℝ → ℝ := fun u => if 0 < qf u then 1 else 0 with hind
  have hindm : Measurable ind :=
    Measurable.ite (measurableSet_lt measurable_const hqfm) measurable_const measurable_const
  have hindi : Integrable ind ν := Integrable.of_bound (C := 1) hindm.aestronglyMeasurable
    (ae_of_all _ fun u => by simp only [hind]; split_ifs <;> simp)
  set H : ℝ → ℝ := fun u => r0 * ind u + ∫ q, K u q ∂ν with hH
  have hHi : Integrable H ν := (hindi.const_mul r0).add hKi.integral_prod_left
  have hlevel : ∀ u, cutoff Qt u * qf u ≤ H u := fun u => by
    refine (hcq u).trans ?_
    have := revenueCurve_le_representation h0 hreg (hqf01 u)
    simp only [hH, hind, hKF u]
    exact this
  have hH0 : ∀ u, 0 ≤ H u := fun u =>
    (mul_nonneg (cutoff_nonneg u) (hqf01 u).1).trans (hlevel u)
  -- the envelope payment
  set Pst : ℝ → ℝ := fun t => t * Qt t - ∫ s in (0 : ℝ)..t, Qt s with hPst
  have hQtii : ∀ x y, IntervalIntegrable Qt volume x y := fun x y => hQm.intervalIntegrable
  have hPstm : Measurable Pst :=
    (measurable_id.mul hQm.measurable).sub
      (intervalIntegral.continuous_primitive hQtii 0).measurable
  have hPle : ∀ᵐ t ∂μ, P t ≤ Pst t := by
    filter_upwards [hpos] with t ht
    have hpay := (hIC t).payment_formula ⟨ht, le_rfl⟩
    have hint : ∫ s in (0 : ℝ)..t, Q s = ∫ s in (0 : ℝ)..t, Qt s :=
      intervalIntegral.integral_congr fun s hs => by
        rw [uIcc_of_le ht] at hs; exact hQeq s hs.1
    simp only [hPst]
    rw [hint, hQeq t ht] at hpay
    linarith
  set G : ℝ → ℝ → ℝ := fun t u => if u < Qt t then cutoff Qt u else 0 with hG
  have hPstG : ∀ t, 0 ≤ t → Pst t = ∫ u, G t u ∂ν := fun t ht =>
    envelope_eq_integral_cutoff hQm hQt01 ht
  have hG0 : ∀ t u, 0 ≤ G t u := fun t u => by
    simp only [hG]; split_ifs
    · exact cutoff_nonneg u
    · exact le_rfl
  have hEm : MeasurableSet {p : ℝ × ℝ | p.2 < Qt p.1} :=
    measurableSet_lt measurable_snd (hQm.measurable.comp measurable_fst)
  have hGm : Measurable (Function.uncurry G) :=
    ((ENNReal.measurable_toReal.comp monotone_cutoffE.measurable).comp measurable_snd).ite
      hEm measurable_const
  -- Tonelli: the envelope revenue is `∫ c u q u du`
  have hlint : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ =
      ∫⁻ u, ENNReal.ofReal (cutoff Qt u * qf u) ∂ν := by
    have step1 : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ =
        ∫⁻ t, ∫⁻ u, ENNReal.ofReal (G t u) ∂ν ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hpos] with t ht
      rw [hPstG t ht]
      refine ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun u => hG0 t u)
      refine Integrable.of_bound (C := t)
        (hGm.comp measurable_prodMk_left).aestronglyMeasurable (ae_of_all _ fun u => ?_)
      simp only [hG]
      split_ifs with hut
      · rw [Real.norm_eq_abs, abs_of_nonneg (cutoff_nonneg u)]; exact cutoff_le ht hut
      · simp [ht]
    rw [step1, lintegral_lintegral_swap (show Measurable (Function.uncurry fun t u =>
      ENNReal.ofReal (G t u)) from ENNReal.measurable_ofReal.comp hGm).aemeasurable]
    refine lintegral_congr fun u => ?_
    have : (fun t => ENNReal.ofReal (G t u)) =
        {t | u < Qt t}.indicator fun _ => ENNReal.ofReal (cutoff Qt u) := by
      funext t; simp only [hG, Set.indicator, mem_ofPred_eq]; split_ifs <;> simp
    rw [this, lintegral_indicator_const (hlevm u), ENNReal.ofReal_mul (cutoff_nonneg u)]
    congr 1
    rw [hqf' u, ofReal_measureReal (measure_ne_top _ _)]
  have hlint_le : ∫⁻ t, ENNReal.ofReal (Pst t) ∂μ ≤ ENNReal.ofReal (∫ u, H u ∂ν) := by
    rw [hlint, ofReal_integral_eq_lintegral_ofReal hHi (ae_of_all _ hH0)]
    exact lintegral_mono fun u => ENNReal.ofReal_le_ofReal (hlevel u)
  have hPstnn : 0 ≤ᵐ[μ] Pst := by
    filter_upwards [hpos] with t ht
    rw [hPstG t ht]
    exact integral_nonneg fun u => hG0 t u
  have hPsti : Integrable Pst μ := by
    refine ⟨hPstm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hPstnn]
    exact lt_of_le_of_lt hlint_le ENNReal.ofReal_lt_top
  have hPH : ∫ t, P t ∂μ ≤ ∫ u, H u ∂ν :=
    calc ∫ t, P t ∂μ ≤ ∫ t, Pst t ∂μ := integral_mono_ae hP hPsti hPle
      _ = (∫⁻ t, ENNReal.ofReal (Pst t) ∂μ).toReal :=
          integral_eq_lintegral_of_nonneg_ae hPstnn hPstm.aestronglyMeasurable
      _ ≤ ∫ u, H u ∂ν :=
          ENNReal.toReal_le_of_le_ofReal (integral_nonneg hH0) hlint_le
  -- evaluate `∫ H` by Fubini
  have hind_int : ∫ u, ind u ∂ν = topAlloc μ Q := by
    have : ind = {u | 0 < qf u}.indicator 1 := by
      funext u; simp [hind, Set.indicator]
    rw [this, integral_indicator_one (measurableSet_lt measurable_const hqfm)]
    rfl
  have hswap : ∫ u, ∫ q, K u q ∂ν ∂ν =
      ∫ q in Ioc (0 : ℝ) 1, rightSlope R q * quantileAlloc μ Q q := by
    rw [integral_integral_swap hKi]
    refine integral_congr_ae (ae_of_all _ fun q => ?_)
    have : (fun u => K u q) = {u | q < qf u}.indicator fun _ => rightSlope R q := by
      funext u; simp [hK, Set.indicator]
    simp only
    rw [this, integral_indicator_const _ (measurableSet_lt measurable_const hqfm), smul_eq_mul,
      mul_comm]
    rfl
  have hHint : ∫ u, H u ∂ν = r0 * topAlloc μ Q +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope R q * quantileAlloc μ Q q := by
    change ∫ u, (r0 * ind u + ∫ q, K u q ∂ν) ∂ν = _
    rw [integral_add (f := fun u => r0 * ind u) (g := fun u => ∫ q, K u q ∂ν)
      (hindi.const_mul r0) hKi.integral_prod_left, integral_const_mul, hind_int, hswap]
  rw [← hHint]
  exact hPH

/-! ### The allocation in quantile space is the allocation at the quantile's price -/

section Rearrangement

/-- Under the uniform law on `(0, 1]`, the interval `(0, a]` has probability `a`, for
`a ∈ [0, 1]`. -/
theorem uniform_real_Ioc {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real (Ioc 0 a) = a := by
  rw [measureReal_restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self,
    min_eq_left ha.2, Real.volume_real_Ioc_of_le ha.1, sub_zero]

theorem uniform_real_Iio {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real (Iio a) = a := by
  have hset : Iio a ∩ Ioc (0 : ℝ) 1 = Ioo 0 a := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, by linarith [ha.2]⟩
  rw [measureReal_restrict_apply measurableSet_Iio, hset, Real.volume_real_Ioo_of_le ha.1,
    sub_zero]

/-- **The level rearrangement of a decreasing function is the function itself.** For `g`
antitone on `(0, 1]` with values in `[0, 1]`, the rearrangement equals `g q` at every
`q ∈ (0, 1)` where `g` is continuous within `(0, 1)`. -/
theorem rearrangement_eq {g : ℝ → ℝ} (hg : AntitoneOn g (Ioc 0 1))
    (hg01 : ∀ w, g w ∈ Icc (0 : ℝ) 1) {q : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hc : ContinuousWithinAt g (Ioo 0 1) q) :
    (volume.restrict (Ioc (0 : ℝ) 1)).real
      {u | q < (volume.restrict (Ioc (0 : ℝ) 1)).real {w | u < g w}} = g q := by
  set ν : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1) with hν
  have hset : {u | q < ν.real {w | u < g w}} = Iio (g q) := by
    ext u
    simp only [mem_ofPred_eq, mem_Iio]
    constructor
    · intro h
      by_contra hu
      push Not at hu
      have hsub : {w | u < g w} ∩ Ioc 0 1 ⊆ Ioo 0 q := by
        rintro w ⟨hw, hw0, hw1⟩
        refine ⟨hw0, lt_of_not_ge fun hqw => ?_⟩
        have := hg ⟨hq.1, hq.2.le⟩ ⟨hw0, hw1⟩ hqw
        change u < g w at hw
        linarith
      have : ν.real {w | u < g w} ≤ q := by
        rw [measureReal_restrict_apply' measurableSet_Ioc]
        calc volume.real ({w | u < g w} ∩ Ioc 0 1) ≤ volume.real (Ioo 0 q) :=
              measureReal_mono hsub (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
          _ = q := by rw [Real.volume_real_Ioo_of_le hq.1.le, sub_zero]
      linarith
    · intro hu
      have hc' : ContinuousWithinAt g (Ioo q 1) q := hc.mono fun x hx => ⟨hq.1.trans hx.1, hx.2⟩
      have hne : (𝓝[Ioo q 1] q).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hq.2.ne]
        exact ⟨le_rfl, hq.2.le⟩
      obtain ⟨w, hw, hwq⟩ := ((hc'.eventually (lt_mem_nhds hu)).and
        self_mem_nhdsWithin).exists
      have hsub : Ioc 0 w ⊆ {w' | u < g w'} := fun w' hw' =>
        lt_of_lt_of_le hw (hg ⟨hw'.1, hw'.2.trans hwq.2.le⟩ ⟨hq.1.trans hwq.1, hwq.2.le⟩ hw'.2)
      calc q < w := hwq.1
        _ = ν.real (Ioc 0 w) := (uniform_real_Ioc ⟨(hq.1.trans hwq.1).le, hwq.2.le⟩).symm
        _ ≤ ν.real {w' | u < g w'} := measureReal_mono hsub
  rw [hset, uniform_real_Iio (hg01 q)]

/-- For `g` antitone on `(0, 1]` with values in `[0, 1]`, the level rearrangement equals `g` at
almost every point of `(0, 1]`: off the countably many discontinuities and the point `1`. -/
theorem rearrangement_ae_eq {g : ℝ → ℝ} (hg : AntitoneOn g (Ioc 0 1))
    (hg01 : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), (volume.restrict (Ioc (0 : ℝ) 1)).real
      {u | q < (volume.restrict (Ioc (0 : ℝ) 1)).real {w | u < g w}} = g q := by
  have hC := (hg.mono Ioo_subset_Ioc_self).countable_not_continuousWithinAt
  have hnull : volume ({x ∈ Ioo (0 : ℝ) 1 | ¬ContinuousWithinAt g (Ioo 0 1) x} ∪ {1}) = 0 :=
    (hC.union (countable_singleton 1)).measure_zero volume
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 hnull] with q hqC hq
  have hq1 : q ≠ 1 := fun h => hqC (Or.inr h)
  have hq' : q ∈ Ioo (0 : ℝ) 1 := ⟨hq.1, lt_of_le_of_ne hq.2 hq1⟩
  have hcont : ContinuousWithinAt g (Ioo 0 1) q := by
    by_contra h
    exact hqC (Or.inl ⟨hq', h⟩)
  exact rearrangement_eq hg hg01 hq' hcont

end Rearrangement

section Pushforward

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- **Level probabilities in quantile space.** For a probability law with `μ (Iio 0) = 0` and
`t ↦ Q (max t 0)` monotone, `levelProb μ Q u` is the probability that
`u < Q (max (quantilePrice μ w) 0)` for a uniform quantile `w ∈ (0, 1]`. -/
theorem levelProb_eq_uniform (h0 : μ (Iio 0) = 0) {Q : ℝ → ℝ}
    (hQm : Monotone fun t => Q (max t 0)) (u : ℝ) :
    levelProb μ Q u = (volume.restrict (Ioc (0 : ℝ) 1)).real
      {w | u < Q (max (quantilePrice μ w) 0)} := by
  have hae := aemeasurable_quantilePrice h0
  have hm : MeasurableSet {t | u < Q (max t 0)} := measurableSet_lt measurable_const hQm.measurable
  rw [levelProb]
  conv_lhs => rw [← map_quantilePrice_restrict_Ioc h0]
  rw [measureReal_def, Measure.map_apply_of_aemeasurable hae hm, ← measureReal_def]
  rfl

end Pushforward

section Corollary

variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

/-- For a probability law with `μ (Iio 0) = 0` and a mechanism incentive compatible at every
type and report in `[0, ∞)` with `Q t ∈ [0, 1]` for `t ≥ 0`, the quantile allocation is the
allocation at the quantile's price, `quantileAlloc μ Q q = Q (quantilePrice μ q)`, at almost every
`q ∈ (0, 1]`. Incentive compatibility is used only through the monotonicity of `Q`. -/
theorem quantileAlloc_ae_eq (h0 : μ (Iio 0) = 0) {Q P : ℝ → ℝ}
    (hIC : ∀ b, IsIncentiveCompatibleOn Q P 0 b) (hQ : ∀ t, 0 ≤ t → Q t ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), quantileAlloc μ Q q = Q (quantilePrice μ q) := by
  have hQmono : MonotoneOn Q (Ici 0) := fun s hs t ht hst =>
    (hIC (max s t)).allocation_monotoneOn ⟨hs, le_max_left _ _⟩ ⟨ht, le_max_right _ _⟩ hst
  have hQm : Monotone fun t => Q (max t 0) := fun s t hst =>
    hQmono (show (0 : ℝ) ≤ max s 0 from le_max_right _ _) (le_max_right _ _)
      (max_le_max_right 0 hst)
  set g : ℝ → ℝ := fun w => Q (max (quantilePrice μ w) 0) with hg
  have hganti : AntitoneOn g (Ioc 0 1) := fun x hx y hy hxy =>
    hQm (antitoneOn_quantilePrice h0 hx hy hxy)
  have hg01 : ∀ w, g w ∈ Icc (0 : ℝ) 1 := fun w => hQ _ (le_max_right _ _)
  have hlev : ∀ u, levelProb μ Q u = (volume.restrict (Ioc (0 : ℝ) 1)).real {w | u < g w} :=
    levelProb_eq_uniform h0 hQm
  have hr := rearrangement_ae_eq hganti hg01
  have hpos : ∀ᵐ q ∂(volume.restrict (Ioc (0 : ℝ) 1)), q ∈ Ioc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Ioc
  filter_upwards [hr, hpos] with q hq hq'
  rw [quantileAlloc]
  simp_rw [hlev]
  rw [hq, hg]
  simp only
  rw [max_eq_left (quantilePrice_nonneg h0 hq'.1 hq'.2)]

omit [IsProbabilityMeasure μ] in
/-- If `0 ≤ M` and `Q t ≤ M` for every `t ≥ 0`, then `topAlloc μ Q ≤ M`, for every measure `μ`.
The hypothesis `0 ≤ M` does not follow from the other one, since `Q` may be negative. -/
theorem topAlloc_le {Q : ℝ → ℝ} {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ t, 0 ≤ t → Q t ≤ M) :
    topAlloc μ Q ≤ M := by
  have hsub : {u | 0 < levelProb μ Q u} ⊆ Iio M := by
    intro u hu
    by_contra h
    simp only [mem_Iio, not_lt] at h
    have hempty : {t | u < Q (max t 0)} = ∅ := by
      ext t
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
      exact (hM _ (le_max_right t 0)).trans h
    have : levelProb μ Q u = 0 := by rw [levelProb, hempty, measureReal_empty]
    change 0 < levelProb μ Q u at hu
    linarith
  calc topAlloc μ Q ≤ (volume.restrict (Ioc (0 : ℝ) 1)).real (Iio M) := measureReal_mono hsub
    _ ≤ M := by
      rw [measureReal_restrict_apply measurableSet_Iio]
      calc volume.real (Iio M ∩ Ioc 0 1) ≤ volume.real (Ioo 0 M) :=
            measureReal_mono (fun x hx => ⟨hx.2.1, hx.1⟩)
              (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
        _ = M := by rw [Real.volume_real_Ioo_of_le hM0, sub_zero]

/-- **Payment is at most virtual revenue, at the quantile's price.** Let `μ` be a probability
law with `μ (Iio 0) = 0` whose curve `R` is concave on `(0, 1]`, and let `(Q, P)` be incentive
compatible at every type and every report in `[0, ∞)`, with `Q t ∈ [0, 1]` for `t ≥ 0`,
nonnegative truthful utility at type `0`, and `P` integrable under `μ`. Then for every `M` with
`Q t ≤ M` for all `t ≥ 0`, `∫ P dμ ≤ r₀ · M + ∫_{(0, 1]} R'(q) Q(quantilePrice μ q) dq`. No
separate sign hypothesis on `M` is needed: `M ≥ Q 0 ≥ 0`. -/
theorem integral_payment_le_virtualRevenue_of_le (h0 : μ (Iio 0) = 0) (hreg : IsRegular μ)
    {Q P : ℝ → ℝ}
    (hIC : ∀ b, IsIncentiveCompatibleOn Q P 0 b) (hQ : ∀ t, 0 ≤ t → Q t ∈ Icc (0 : ℝ) 1)
    (hU : 0 ≤ truthfulUtility Q P 0) (hP : Integrable P μ) {M : ℝ}
    (hM : ∀ t, 0 ≤ t → Q t ≤ M) :
    ∫ t, P t ∂μ ≤ limitAtZero (revenueCurve μ) * M +
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) := by
  have hnn : ∀ x ∈ Ioc (0 : ℝ) 1, 0 ≤ revenueCurve μ x := fun x hx =>
    revenueCurve_nonneg_of h0 (Ioc_subset_Icc_self hx)
  have h := integral_payment_le_virtualRevenue h0 hreg hIC hQ hU hP
  have hcongr : ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * quantileAlloc μ Q q =
      ∫ q in Ioc (0 : ℝ) 1, rightSlope (revenueCurve μ) q * Q (quantilePrice μ q) :=
    integral_congr_ae (by
      filter_upwards [quantileAlloc_ae_eq h0 hIC hQ] with q hq
      rw [hq])
  have hM0 : 0 ≤ M := ((hQ 0 le_rfl).1).trans (hM 0 le_rfl)
  have htop := mul_le_mul_of_nonneg_left (topAlloc_le (μ := μ) hM0 hM)
    (limitAtZero_nonneg hreg hnn)
  linarith

end Corollary

end MathlibExt.GameTheory.MechanismDesign.SingleItemPricing
