/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AcceptanceCurse
public import Domains.Economics.MarriageMarketEquilibrium
import MathlibExt.MeasureTheory.Integral.ProductsOfIntegralsIdentity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Increasing equilibria exhibit positive assortative mating

In the marriage market with noisy signals, let the two sides follow reservation-signal strategies
with nondecreasing thresholds in a nontrivial matching equilibrium. A man's probability of marriage
in a meeting is an integral over the women's types, and the types of his spouse have a density
that has a monotone likelihood ratio in his type; so, when both marriage probabilities are
positive, the spouse's type distribution of a higher type of man dominates that of a lower type in
the sense of first-order stochastic dominance, and the same holds for women.

## Main results

* `Domains.Economics.MarriageMarketWithNoisySignals.positive_assortative_mating`: the marriage
  probability formula and positive assortative mating, for men and for women.
-/

namespace Domains.Economics.MarriageMarketWithNoisySignals

open MeasureTheory Set WantedExt.Economics.MarriageMarketWithNoisySignals

/-! ### Tails of the signal -/

section Tail

variable (P : Population)

private theorem tail_eq_one_sub {w y : ℝ} (hw : w ∈ P.signals) (hy : y ∈ P.types) :
    ∫ r in Icc w P.signalUpper, P.signalDensity r y =
      1 - cumulativeDensity P.signalLower P.signalDensity w y := by
  have h1 := P.signal_integral y hy
  have hint : IntegrableOn (fun r => P.signalDensity r y) P.signals :=
    (Population.signalDensity_continuousOn_fst P hy).integrableOn_compact isCompact_Icc
  rw [← Icc_union_Ioc_eq_Icc hw.1 hw.2, setIntegral_union
    (disjoint_left.mpr fun r (hr : r ∈ Icc P.signalLower w) (hr' : r ∈ Ioc w P.signalUpper) =>
      (not_lt.mpr hr.2) hr'.1) measurableSet_Ioc (hint.mono_set (Icc_subset_Icc le_rfl hw.2))
    (hint.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hw.1 le_rfl)))] at h1
  rw [integral_Icc_eq_integral_Ioc, cumulativeDensity]
  linarith

-- For thresholds `w ≤ w'` and types `y ≤ y'`, the tails are log-supermodular.
private theorem tail_tp2 {w w' y y' : ℝ} (hw : w ∈ P.signals) (hw' : w' ∈ P.signals)
    (hww' : w ≤ w') (hy : y ∈ P.types) (hy' : y' ∈ P.types) (hyy' : y ≤ y') :
    (∫ r in Icc w P.signalUpper, P.signalDensity r y') *
        (∫ r in Icc w' P.signalUpper, P.signalDensity r y) ≤
      (∫ r in Icc w' P.signalUpper, P.signalDensity r y') *
        ∫ r in Icc w P.signalUpper, P.signalDensity r y := by
  have hD : Ico w w' ⊆ P.signals := fun r hr => ⟨hw.1.trans hr.1, hr.2.le.trans hw'.2⟩
  have hT : Icc w' P.signalUpper ⊆ P.signals := Icc_subset_Icc hw'.1 le_rfl
  have e : ∀ z ∈ P.types, ∫ r in Icc w P.signalUpper, P.signalDensity r z =
      (∫ r in Ico w w', P.signalDensity r z) + ∫ r in Icc w' P.signalUpper, P.signalDensity r z :=
    fun z hz => by
      have hint : IntegrableOn (fun r => P.signalDensity r z) P.signals :=
        (Population.signalDensity_continuousOn_fst P hz).integrableOn_compact isCompact_Icc
      rw [← Ico_union_Icc_eq_Icc hww' hw'.2, setIntegral_union
        (disjoint_left.mpr fun r (hr : r ∈ Ico w w') (hr' : r ∈ Icc w' P.signalUpper) =>
          (not_le.mpr hr.2) hr'.1) measurableSet_Icc (hint.mono_set hD) (hint.mono_set hT)]
  have hmlr := Population.mlr_setIntegral P measurableSet_Icc measurableSet_Ico hT hD
    (fun a ha c hc => hc.2.le.trans ha.1) hy hy' hyy'
  rw [e y hy, e y' hy']
  nlinarith [hmlr]

private theorem aestronglyMeasurable_tail {w : ℝ} (hw : P.signalLower ≤ w) :
    AEStronglyMeasurable (fun t => ∫ r in Icc w P.signalUpper, P.signalDensity r t)
      (volume.restrict P.types) := by
  classical
  obtain ⟨G, hGm, hGeq⟩ : ∃ G : ℝ × ℝ → ℝ, Measurable G ∧
      ∀ z ∈ P.signals ×ˢ P.types, G z = P.signalDensity z.1 z.2 :=
    ⟨_, P.signal_continuous.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      (measurableSet_Icc.prod measurableSet_Icc), fun z hz => Set.piecewise_eq_of_mem _ _ _ hz⟩
  have hF : StronglyMeasurable (Function.uncurry fun t r =>
      (Icc w P.signalUpper).indicator (fun r => G (r, t)) r) := by
    have e : (Function.uncurry fun t r => (Icc w P.signalUpper).indicator (fun r => G (r, t)) r) =
        (Prod.snd ⁻¹' Icc w P.signalUpper).indicator (fun z : ℝ × ℝ => G (z.2, z.1)) := by
      funext z
      simp [Function.uncurry, Set.indicator_apply]
    rw [e]
    exact ((hGm.comp (measurable_snd.prodMk measurable_fst)).indicator
      (measurableSet_Icc.preimage measurable_snd)).stronglyMeasurable
  refine (hF.integral_prod_right (ν := volume)).aestronglyMeasurable.congr ?_
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => ?_)
  dsimp only
  rw [integral_indicator measurableSet_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun r hr => ?_
  exact hGeq (r, t) ⟨⟨hw.trans hr.1, hr.2⟩, ht⟩

end Tail

/-! ### Reservation strategies -/

private theorem acceptanceSet_eq_Icc' {own seen : Population} {σ : StationaryProfile}
    {t : ℝ → ℝ} (hσ : IsReservationProfile own seen σ t) {x : ℝ} (hx : x ∈ own.types) :
    acceptanceSet seen σ x = Icc (t x) seen.signalUpper := by
  ext s
  simp only [acceptanceSet, Set.mem_sep_iff, mem_Icc]
  constructor
  · rintro ⟨hs, h⟩
    exact ⟨((hσ x hx).2 s hs).1 h, hs.2⟩
  · rintro ⟨h1, h2⟩
    have hs : s ∈ seen.signals := ⟨(hσ x hx).1.1.trans h1, h2⟩
    exact ⟨hs, ((hσ x hx).2 s hs).2 h1⟩

/- The unnormalized density of the partner's type `x` for an own-side member of type `y`. -/
private noncomputable def kernel (partner own : Population) (θhat ωhat : ℝ → ℝ) (x y : ℝ) : ℝ :=
  (1 - cumulativeDensity own.signalLower own.signalDensity (ωhat x) y) *
    (1 - cumulativeDensity partner.signalLower partner.signalDensity (θhat y) x) *
      partner.density x

section OneSide

variable {partner own : Population} {W : StationaryProfile} {θhat ωhat : ℝ → ℝ}

private theorem kernel_eq (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) {x y : ℝ} (hx : x ∈ partner.types)
    (hy : y ∈ own.types) :
    kernel partner own θhat ωhat x y =
      (∫ r in Icc (ωhat x) own.signalUpper, own.signalDensity r y) *
        (∫ r in Icc (θhat y) partner.signalUpper, partner.signalDensity r x) *
          partner.density x := by
  rw [kernel, tail_eq_one_sub own (hW x hx).1 hy, tail_eq_one_sub partner (hθs y hy) hx]

private theorem partnerAcceptance_eq_tail' (hW : IsReservationProfile partner own W ωhat)
    {x : ℝ} (hx : x ∈ partner.types) (y : ℝ) :
    partnerAcceptance own W x y = ∫ r in Icc (ωhat x) own.signalUpper, own.signalDensity r y := by
  rw [partnerAcceptance, acceptanceSet_eq_Icc' hW hx]

private theorem integrableOn_kernel (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) {y : ℝ} (hy : y ∈ own.types) :
    IntegrableOn (fun x => kernel partner own θhat ωhat x y) partner.types := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn partner.density_continuous
  have hmeas : AEStronglyMeasurable (fun x => kernel partner own θhat ωhat x y)
      (volume.restrict partner.types) := by
    have h := (((measurable_partnerAcceptance own W hy).aestronglyMeasurable.restrict).mul
      (aestronglyMeasurable_tail partner (hθs y hy).1)).mul
      (partner.density_continuous.aestronglyMeasurable measurableSet_Icc)
    refine h.congr ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_))
    simp only [Pi.mul_apply]
    rw [kernel_eq hW hθs hx hy, partnerAcceptance_eq_tail' hW hx]
  -- A tail of the signal density from a threshold in range lies in `[0, 1]`.
  have htail : ∀ (P : Population) {w z : ℝ}, P.signalLower ≤ w → z ∈ P.types →
      ‖∫ r in Icc w P.signalUpper, P.signalDensity r z‖ ≤ 1 := fun P w z hw hz => by
    rw [Real.norm_eq_abs, abs_of_nonneg (setIntegral_nonneg measurableSet_Icc fun r hr =>
      (P.signal_pos r ⟨hw.trans hr.1, hr.2⟩ z hz).le), ← P.signal_integral z hz]
    exact setIntegral_mono_set
      ((Population.signalDensity_continuousOn_fst P hz).integrableOn_compact isCompact_Icc)
      ((ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun r hr => (P.signal_pos r hr z hz).le))
      (Filter.Eventually.of_forall fun r hr => ⟨hw.trans hr.1, hr.2⟩)
  refine ⟨hmeas, .restrict_of_bounded (C := 1 * 1 * C) measure_Icc_lt_top ?_⟩
  refine (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun x hx => ?_)
  rw [kernel_eq hW hθs hx hy, norm_mul, norm_mul]
  exact mul_le_mul (mul_le_mul (htail own (hW x hx).1.1 hy) (htail partner (hθs y hy).1 hx)
    (norm_nonneg _) zero_le_one) (hC x hx) (norm_nonneg _) (by norm_num)

-- The kernel is log-supermodular in the two types.
private theorem kernel_tp2 (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) (hθ : MonotoneOn θhat own.types)
    (hω : MonotoneOn ωhat partner.types) {s t y y' : ℝ} (hs : s ∈ partner.types)
    (ht : t ∈ partner.types) (hst : s ≤ t) (hy : y ∈ own.types) (hy' : y' ∈ own.types)
    (hyy' : y ≤ y') :
    kernel partner own θhat ωhat s y' * kernel partner own θhat ωhat t y ≤
      kernel partner own θhat ωhat t y' * kernel partner own θhat ωhat s y := by
  rw [kernel_eq hW hθs hs hy', kernel_eq hW hθs ht hy, kernel_eq hW hθs ht hy',
    kernel_eq hW hθs hs hy]
  set A := fun x z => ∫ r in Icc (ωhat x) own.signalUpper, own.signalDensity r z with hA
  set B := fun x z => ∫ r in Icc (θhat z) partner.signalUpper, partner.signalDensity r x with hB
  have hAineq : A s y' * A t y ≤ A t y' * A s y :=
    tail_tp2 own (hW s hs).1 (hW t ht).1 (hω hs ht hst) hy hy' hyy'
  have hBineq : B t y * B s y' ≤ B t y' * B s y :=
    tail_tp2 partner (hθs y hy) (hθs y' hy') (hθ hy hy' hyy') hs ht hst
  -- A tail of the signal density from a threshold in range is nonnegative.
  have hnn : ∀ (P : Population) {w z : ℝ}, P.signalLower ≤ w → z ∈ P.types →
      0 ≤ ∫ r in Icc w P.signalUpper, P.signalDensity r z := fun P w z hw hz =>
    setIntegral_nonneg measurableSet_Icc fun r hr => (P.signal_pos r ⟨hw.trans hr.1, hr.2⟩ z hz).le
  have hA1 : 0 ≤ A s y' * A t y :=
    mul_nonneg (hnn own (hW s hs).1.1 hy') (hnn own (hW t ht).1.1 hy)
  have hB1 : 0 ≤ B t y * B s y' :=
    mul_nonneg (hnn partner (hθs y hy).1 ht) (hnn partner (hθs y' hy').1 hs)
  have hF : 0 ≤ partner.density s * partner.density t :=
    mul_nonneg (partner.density_pos s hs).le (partner.density_pos t ht).le
  have key := mul_le_mul_of_nonneg_right (mul_le_mul hAineq hBineq hB1
    (le_trans hA1 hAineq)) hF
  calc A s y' * B s y' * partner.density s * (A t y * B t y * partner.density t)
      = A s y' * A t y * (B t y * B s y') * (partner.density s * partner.density t) := by ring
    _ ≤ A t y' * A s y * (B t y' * B s y) * (partner.density s * partner.density t) := key
    _ = A t y' * B t y' * partner.density t * (A s y * B s y * partner.density s) := by ring

private theorem marriage_probability_eq (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) {y : ℝ} (hy : y ∈ own.types) :
    ∫ θ in Icc (θhat y) partner.signalUpper,
        acceptanceProbability partner own W θ y * partner.marginal θ =
      ∫ x in partner.types, kernel partner own θhat ωhat x y := by
  have hc := hθs y hy
  have hCs : Icc (θhat y) partner.signalUpper ⊆ partner.signals := Icc_subset_Icc hc.1 le_rfl
  have h1 : ∀ θ ∈ Icc (θhat y) partner.signalUpper,
      acceptanceProbability partner own W θ y * partner.marginal θ =
        ∫ x in partner.types, partnerAcceptance own W x y *
          (partner.signalDensity θ x * partner.density x) := by
    intro θ hθ'
    have hm := (Population.marginal_pos partner (hCs hθ')).ne'
    rw [acceptanceProbability, ← integral_mul_const]
    refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
    simp only [Population.posterior]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Icc h1]
  have hK : IsCompact (Icc (θhat y) partner.signalUpper ×ˢ partner.types) :=
    isCompact_Icc.prod isCompact_Icc
  have hcont : ContinuousOn (fun z : ℝ × ℝ => partner.signalDensity z.1 z.2 * partner.density z.2)
      (Icc (θhat y) partner.signalUpper ×ˢ partner.types) :=
    (partner.signal_continuous.mono (prod_mono hCs subset_rfl)).mul
      (partner.density_continuous.comp continuousOn_snd fun z hz => hz.2)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  have hint : Integrable (Function.uncurry fun θ x => partnerAcceptance own W x y *
      (partner.signalDensity θ x * partner.density x))
      ((volume.restrict (Icc (θhat y) partner.signalUpper)).prod
        (volume.restrict partner.types)) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    refine ⟨?_, .restrict_of_bounded (C := 1 * C) hK.measure_lt_top ?_⟩
    · exact ((measurable_partnerAcceptance own W hy).comp
        measurable_snd).aestronglyMeasurable.restrict.mul
          (hcont.aestronglyMeasurable (measurableSet_Icc.prod measurableSet_Icc))
    · refine (ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)).2
        (ae_of_all _ fun z hz => ?_)
      simp only [Function.uncurry]
      rw [norm_mul]
      refine mul_le_mul ?_ (hC z hz) (norm_nonneg _) zero_le_one
      rw [Real.norm_eq_abs, abs_of_nonneg (partnerAcceptance_nonneg own W hy _)]
      exact partnerAcceptance_le_one own W hy _
  rw [integral_integral_swap hint]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have e : (fun θ => partnerAcceptance own W x y * (partner.signalDensity θ x * partner.density x))
      = fun θ => partnerAcceptance own W x y * partner.density x * partner.signalDensity θ x := by
    funext θ
    ring
  rw [e, integral_const_mul, partnerAcceptance_eq_tail' hW hx, kernel_eq hW hθs hx hy]
  ring

private theorem stochastic_dominance (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) (hθ : MonotoneOn θhat own.types)
    (hω : MonotoneOn ωhat partner.types) {y'' y' : ℝ} (hy'' : y'' ∈ own.types)
    (hy' : y' ∈ own.types) (hlt : y'' < y')
    (hpos' : 0 < ∫ x in partner.types, kernel partner own θhat ωhat x y')
    (hpos'' : 0 < ∫ x in partner.types, kernel partner own θhat ωhat x y'') (x₀ : ℝ) :
    (∫ t in partner.types ∩ Iic x₀, kernel partner own θhat ωhat t y') /
        (∫ t in partner.types, kernel partner own θhat ωhat t y') ≤
      (∫ t in partner.types ∩ Iic x₀, kernel partner own θhat ωhat t y'') /
        ∫ t in partner.types, kernel partner own θhat ωhat t y'' := by
  set g := fun t => kernel partner own θhat ωhat t y'' with hg
  set h := fun t => kernel partner own θhat ωhat t y' with hh
  set f : ℝ → ℝ := (Iic x₀).indicator 1 with hf
  set z : ℝ → ℝ := fun _ => 1 with hz
  have hgi : IntegrableOn g partner.types := integrableOn_kernel hW hθs hy''
  have hhi : IntegrableOn h partner.types := integrableOn_kernel hW hθs hy'
  have hfm : AEStronglyMeasurable f (volume.restrict partner.types) :=
    (measurable_one.indicator measurableSet_Iic).aestronglyMeasurable
  have hfb : ∀ᵐ t ∂(volume.restrict partner.types), ‖f t‖ ≤ 1 :=
    ae_of_all _ fun t => by
      by_cases ht : t ∈ Iic x₀ <;> simp [hf, ht]
  have hfi : IntegrableOn f partner.types :=
    ⟨hfm, .restrict_of_bounded (C := 1) measure_Icc_lt_top hfb⟩
  have hzi : IntegrableOn z partner.types := integrableOn_const measure_Icc_lt_top.ne
  have hfg : IntegrableOn (fun t => f t * g t) partner.types := hgi.bdd_mul hfm hfb
  have hfh : IntegrableOn (fun t => f t * h t) partner.types := hhi.bdd_mul hfm hfb
  have hzh : IntegrableOn (fun t => z t * h t) partner.types := by simpa [hz] using hhi
  have hgz : IntegrableOn (fun t => g t * z t) partner.types := by simpa [hz] using hgi
  have e := MathlibExt.Economics.IntegralIdentityWanted.integral_identity_products_of_integrals
    partner.typeLower partner.typeUpper f g h z hfi hgi hhi hzi hfg hzh hfh hgz
  have hT : MeasurableSet {q : ℝ × ℝ | q ∈ Icc partner.typeLower partner.typeUpper ×ˢ
      Icc partner.typeLower partner.typeUpper ∧ q.1 < q.2} :=
    (measurableSet_Icc.prod measurableSet_Icc).inter
      (measurableSet_lt measurable_fst measurable_snd)
  have h0 := setIntegral_nonneg (μ := volume) (f := fun q : ℝ × ℝ =>
      (f q.1 * z q.2 - f q.2 * z q.1) * (g q.1 * h q.2 - g q.2 * h q.1)) hT fun q hq => by
    have hs := hq.1.1
    have ht := hq.1.2
    have hfst : 0 ≤ f q.1 * z q.2 - f q.2 * z q.1 := by
      by_cases h1 : q.1 ≤ x₀
      · by_cases h2 : q.2 ≤ x₀ <;> simp [hf, hz, h1, h2]
      · have h2 : ¬ q.2 ≤ x₀ := fun h => h1 (hq.2.le.trans h)
        simp [hf, hz, h1, h2]
    have htp := kernel_tp2 hW hθs hθ hω hs ht hq.2.le hy'' hy' hlt.le
    refine mul_nonneg hfst ?_
    change 0 ≤ kernel partner own θhat ωhat q.1 y'' * kernel partner own θhat ωhat q.2 y' -
      kernel partner own θhat ωhat q.2 y'' * kernel partner own θhat ωhat q.1 y'
    linarith
  have hzh' : ∫ t in partner.types, z t * h t = ∫ t in partner.types, h t := by simp [hz]
  have hgz' : ∫ t in partner.types, g t * z t = ∫ t in partner.types, g t := by simp [hz]
  have hfg' : ∫ t in partner.types, f t * g t = ∫ t in partner.types ∩ Iic x₀, g t := by
    rw [← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    by_cases ht : t ∈ Iic x₀ <;> simp [hf, ht]
  have hfh' : ∫ t in partner.types, f t * h t = ∫ t in partner.types ∩ Iic x₀, h t := by
    rw [← setIntegral_indicator measurableSet_Iic]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    by_cases ht : t ∈ Iic x₀ <;> simp [hf, ht]
  change (∫ t in Icc partner.typeLower partner.typeUpper, f t * g t) *
      (∫ t in Icc partner.typeLower partner.typeUpper, z t * h t) -
      (∫ t in Icc partner.typeLower partner.typeUpper, f t * h t) *
      (∫ t in Icc partner.typeLower partner.typeUpper, g t * z t) = _ at e
  rw [div_le_div_iff₀ hpos' hpos'']
  change (∫ t in partner.types ∩ Iic x₀, h t) * (∫ t in partner.types, g t) ≤
    (∫ t in partner.types ∩ Iic x₀, g t) * ∫ t in partner.types, h t
  have e' : (∫ t in partner.types, f t * g t) * (∫ t in partner.types, z t * h t) -
      (∫ t in partner.types, f t * h t) * (∫ t in partner.types, g t * z t) ≥ 0 := by
    change (∫ t in Icc partner.typeLower partner.typeUpper, f t * g t) *
      (∫ t in Icc partner.typeLower partner.typeUpper, z t * h t) -
      (∫ t in Icc partner.typeLower partner.typeUpper, f t * h t) *
      (∫ t in Icc partner.typeLower partner.typeUpper, g t * z t) ≥ 0
    rw [e]
    exact h0
  rw [hzh', hgz', hfg', hfh'] at e'
  linarith

private theorem one_side (hW : IsReservationProfile partner own W ωhat)
    (hθs : ∀ y ∈ own.types, θhat y ∈ partner.signals) (hθ : MonotoneOn θhat own.types)
    (hω : MonotoneOn ωhat partner.types) :
    (∀ y ∈ own.types, ∫ θ in Icc (θhat y) partner.signalUpper,
        acceptanceProbability partner own W θ y * partner.marginal θ =
          ∫ x in partner.types, kernel partner own θhat ωhat x y) ∧
    ∀ y'' ∈ own.types, ∀ y' ∈ own.types, y'' < y' →
      0 < ∫ x in partner.types, kernel partner own θhat ωhat x y' →
      0 < ∫ x in partner.types, kernel partner own θhat ωhat x y'' →
      ∀ x, (∫ t in partner.types ∩ Iic x, kernel partner own θhat ωhat t y') /
          (∫ t in partner.types, kernel partner own θhat ωhat t y') ≤
        (∫ t in partner.types ∩ Iic x, kernel partner own θhat ωhat t y'') /
          ∫ t in partner.types, kernel partner own θhat ωhat t y'' :=
  ⟨fun _ hy => marriage_probability_eq hW hθs hy,
    fun _ hy'' _ hy' hlt hpos' hpos'' x =>
      stochastic_dominance hW hθs hθ hω hy'' hy' hlt hpos' hpos'' x⟩

end OneSide

-- The general form of `positive_assortative_mating`: it assumes only that the two sides follow
-- reservation-signal strategies with nondecreasing thresholds, not that the profiles form a
-- (nontrivial) matching equilibrium. Lean reads `x / 0` as `0`, so the spouse's distribution
-- function is `0` at a type whose marriage probability is `0`; the dominance assumes both
-- probabilities positive.
public theorem positive_assortative_mating_of_isReservationProfile (p : Market)
    {W H : StationaryProfile} {θhat ωhat : ℝ → ℝ}
    (hW : IsReservationProfile p.women p.men W ωhat)
    (hH : IsReservationProfile p.men p.women H θhat)
    (hθ : MonotoneOn θhat p.men.types) (hω : MonotoneOn ωhat p.women.types) :
    let kM : ℝ → ℝ → ℝ := fun x y =>
      (1 - cumulativeDensity p.men.signalLower p.men.signalDensity (ωhat x) y) *
        (1 - cumulativeDensity p.women.signalLower p.women.signalDensity (θhat y) x) *
          p.women.density x
    let kW : ℝ → ℝ → ℝ := fun y x =>
      (1 - cumulativeDensity p.women.signalLower p.women.signalDensity (θhat y) x) *
        (1 - cumulativeDensity p.men.signalLower p.men.signalDensity (ωhat x) y) *
          p.men.density y
    (∀ y ∈ p.men.types, ∫ θ in Icc (θhat y) p.women.signalUpper,
        acceptanceProbability p.women p.men W θ y * p.women.marginal θ =
          ∫ x in p.women.types, kM x y) ∧
    (∀ y'' ∈ p.men.types, ∀ y' ∈ p.men.types, y'' < y' →
      0 < ∫ x in p.women.types, kM x y' → 0 < ∫ x in p.women.types, kM x y'' →
      ∀ x, (∫ t in p.women.types ∩ Iic x, kM t y') / (∫ t in p.women.types, kM t y') ≤
        (∫ t in p.women.types ∩ Iic x, kM t y'') / ∫ t in p.women.types, kM t y'') ∧
    (∀ x ∈ p.women.types, ∫ ω in Icc (ωhat x) p.men.signalUpper,
        acceptanceProbability p.men p.women H ω x * p.men.marginal ω =
          ∫ y in p.men.types, kW y x) ∧
    ∀ x'' ∈ p.women.types, ∀ x' ∈ p.women.types, x'' < x' →
      0 < ∫ y in p.men.types, kW y x' → 0 < ∫ y in p.men.types, kW y x'' →
      ∀ y, (∫ t in p.men.types ∩ Iic y, kW t x') / (∫ t in p.men.types, kW t x') ≤
        (∫ t in p.men.types ∩ Iic y, kW t x'') / ∫ t in p.men.types, kW t x'' := by
  intro kM kW
  have hm := one_side hW (fun y hy => (hH y hy).1) hθ hω
  have hw := one_side (partner := p.men) (own := p.women) hH (fun x hx => (hW x hx).1) hω hθ
  exact ⟨hm.1, hm.2, hw.1, hw.2⟩

/-- **Increasing equilibria exhibit positive assortative mating.** In the marriage market with
noisy signals, let the women's types $x$ have density $f$ on $[\underline x, \bar x]$ and let a
woman of type $x$ generate signals $\theta \in [\underline\theta, \bar\theta]$ with density
$m(\theta \mid x)$ and distribution function $M(\theta \mid x)$; let the men's types $y$ have
density $g$, their signals $\omega$ density $n(\omega \mid y)$ and distribution function
$N(\omega \mid y)$. Let the women's profile and the men's profile form a nontrivial matching
equilibrium in reservation-signal strategies, a man of type $y$ accepting a woman whose signal is at
least $\hat\theta^*(y)$ and a woman of type $x$ accepting a man whose signal is at least
$\hat\omega^*(x)$, with $\hat\theta^*$ and $\hat\omega^*$ nondecreasing. Write $a(\theta, y)$ for
the probability that a man of type $y$ who observes the signal $\theta$ is accepted, and $m$ for the
density of the women's signals. Then for every type $y$ of man, his probability of marriage in a
meeting is

$$\int_{\hat\theta^*(y)}^{\bar\theta} a(\theta, y)\, m(\theta)\, d\theta =
\int_{\underline x}^{\bar x} k(x, y)\, dx,$$

where $k(x, y) = \bigl(1 - N(\hat\omega^*(x) \mid y)\bigr) \bigl(1 - M(\hat\theta^*(y) \mid x)\bigr)
f(x)$. When it is positive, his spouse's type has density
$\pi^*(x \mid y) = k(x, y) / \int k(t, y)\, dt$ with distribution function
$\Pi^*(x \mid y) = \int_{\underline x}^{x} \pi^*(t \mid y)\, dt$. If
$y' > y''$ and both marriage probabilities are positive, then $\Pi^*(x \mid y') \le
\Pi^*(x \mid y'')$ for every $x$: the equilibrium exhibits positive assortative mating. The same
holds for women, with the roles of the two sides exchanged.

That the profiles form a nontrivial matching equilibrium is kept to match the stated result and is
not needed by the proof, which uses only the reservation-signal form of the strategies and the
monotonicity of the thresholds.

Source: Derived here from the [Increasing equilibria exhibit positive assortative mating](https://github.com/facebookresearch/atlas-lean/blob/442a2bb648658b79ba7127ef204998f0ed80745d/graph/roadmap/Economics/labor-and-distribution/search-frictions-matching-and-efficiency/matching-with-noisy-signals/increasing-equilibria-exhibit-positive-assortative-mating.md), which credits [H. Chade, *Matching with noise and the acceptance curse* (Section 3.3, Theorem 2 and its proof (p. 97))][chade2006matching] (not read; unverified). -/
public theorem positive_assortative_mating (p : Market) {W H : StationaryProfile}
    {θhat ωhat : ℝ → ℝ}
    (hN : IsNontrivial p (matchingEquilibriumSpecification p).equilibrium W H θhat ωhat)
    (hθ : MonotoneOn θhat p.men.types) (hω : MonotoneOn ωhat p.women.types) :
    let kM : ℝ → ℝ → ℝ := fun x y =>
      (1 - cumulativeDensity p.men.signalLower p.men.signalDensity (ωhat x) y) *
        (1 - cumulativeDensity p.women.signalLower p.women.signalDensity (θhat y) x) *
          p.women.density x
    let kW : ℝ → ℝ → ℝ := fun y x =>
      (1 - cumulativeDensity p.women.signalLower p.women.signalDensity (θhat y) x) *
        (1 - cumulativeDensity p.men.signalLower p.men.signalDensity (ωhat x) y) *
          p.men.density y
    (∀ y ∈ p.men.types, ∫ θ in Icc (θhat y) p.women.signalUpper,
        acceptanceProbability p.women p.men W θ y * p.women.marginal θ =
          ∫ x in p.women.types, kM x y) ∧
    (∀ y'' ∈ p.men.types, ∀ y' ∈ p.men.types, y'' < y' →
      0 < ∫ x in p.women.types, kM x y' → 0 < ∫ x in p.women.types, kM x y'' →
      ∀ x, (∫ t in p.women.types ∩ Iic x, kM t y') / (∫ t in p.women.types, kM t y') ≤
        (∫ t in p.women.types ∩ Iic x, kM t y'') / ∫ t in p.women.types, kM t y'') ∧
    (∀ x ∈ p.women.types, ∫ ω in Icc (ωhat x) p.men.signalUpper,
        acceptanceProbability p.men p.women H ω x * p.men.marginal ω =
          ∫ y in p.men.types, kW y x) ∧
    ∀ x'' ∈ p.women.types, ∀ x' ∈ p.women.types, x'' < x' →
      0 < ∫ y in p.men.types, kW y x' → 0 < ∫ y in p.men.types, kW y x'' →
      ∀ y, (∫ t in p.men.types ∩ Iic y, kW t x') / (∫ t in p.men.types, kW t x') ≤
        (∫ t in p.men.types ∩ Iic y, kW t x'') / ∫ t in p.men.types, kW t x'' := by
  exact positive_assortative_mating_of_isReservationProfile p hN.2.2.1 hN.2.1 hθ hω

end Domains.Economics.MarriageMarketWithNoisySignals
