/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Labor.DirectedSearchMarket

/-!
# Tests for directed search markets

The realized type is, by definition, the subtype of the market data that satisfy the conditions.
A market in which every firm posts the wage `0`, each worker sends one application to a firm drawn
uniformly, and every queue is Poisson with mean `b`, meets every condition for each worker mass
`b > 0`, so the type is inhabited.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

open WantedExt.Economics.DirectedSearchMarketWanted

namespace DomainsTest.Economics.Labor.DirectedSearchMarket

-- The realized type is the subtype of the market data that satisfy the conditions.
example (b : ℝ) (hb : 0 < b) (N : ℕ) (hN : 1 ≤ N) :
    (DirectedSearchMarket b hb N hN).1 = {M : MarketData N // IsDirectedSearchMarket b N M} :=
  (DirectedSearchMarket b hb N hN).2

section OneApplication

variable (b : ℝ) (hb : 0 < b)

-- Lebesgue measure on the firms `[0, 1]`.
noncomputable abbrev firmLaw : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)

instance instIsProbabilityMeasureFirmLaw : IsProbabilityMeasure firmLaw :=
  ⟨by simp [firmLaw, Real.volume_Icc]⟩

-- The probability `1 - e^{-b}` that a firm receives an application.
noncomputable def applicantProb : unitInterval :=
  ⟨1 - Real.exp (-b), by
    have h1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : 0 < Real.exp (-b) := Real.exp_pos _
    constructor <;> linarith⟩

-- The probability `(1 - e^{-b}) / b` that an application receives an offer.
noncomputable def offerProb : unitInterval :=
  ⟨(1 - Real.exp (-b)) / b, by
    have h1 : Real.exp (-b) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    have h2 : -b + 1 ≤ Real.exp (-b) := Real.add_one_le_exp (-b)
    constructor
    · exact div_nonneg (by linarith) hb.le
    · rw [div_le_one hb]
      linarith⟩

-- The law of the offers to a one-wage portfolio.
noncomputable abbrev offerLaw : Measure (Fin 1 → Bool) :=
  Measure.pi fun _ => bernoulliMeasure true false (offerProb b hb)

-- The law of the offers to a portfolio whose only application is the tagged one.
noncomputable abbrev taggedOfferLaw : Measure (Fin 1 → Bool) :=
  Measure.pi fun k : Fin 1 =>
    bernoulliMeasure true false (if k = (0 : Fin 1) then 1 else offerProb b hb)

-- The marked profile of an application to a firm posting `w`.
abbrev profileAt (w : unitInterval) : ApplicationProfile 1 := (fun _ => w, 0)

-- Every firm posts the wage `0`, each worker applies to one firm drawn uniformly, and the queue
-- at every wage is `b`.
noncomputable def market : MarketData 1 where
  workers := volume.restrict (Icc 0 b)
  firms := firmLaw
  wage := fun _ => 0
  strategy := fun _ => ⟨Measure.pi fun _ => firmLaw, inferInstance⟩
  queue := fun _ => b.toNNReal
  arrivals := fun _ => ⟨poissonMeasure b.toNNReal, inferInstance⟩
  selection := fun _ => uniformOn univ
  q := fun _ => applicantProb b hb
  p := fun _ => offerProb b hb
  offers := fun _ => ⟨offerLaw b hb, inferInstance⟩
  acceptance := fun a o => uniformOn (bestOffers 1 a o)
  applicantProfile := fun w => ⟨Measure.dirac (profileAt w), inferInstance⟩
  chosenApplicant := fun w => ⟨(Measure.dirac (profileAt w)).prod (taggedOfferLaw b hb),
    inferInstance⟩
  output := 1
  workerPayoff := fun w => (w : ℝ)
  firmPayoff := fun w => 1 - (w : ℝ)
  utility := fun a =>
    ∫ o, (∫ k, ((a k : unitInterval) : ℝ) ∂uniformOn (bestOffers 1 a o)) ∂offerLaw b hb
  psi := fun _ => 0
  profit := fun w => (applicantProb b hb : ℝ) * (1 - ((0 : unitInterval) : ℝ)) * (1 - (w : ℝ))

-- The queue length is `b`.
lemma coe_queue (w : unitInterval) : ((market b hb).queue w : ℝ) = b :=
  Real.coe_toNNReal b hb.le

-- The integral of a function of the first application against the uniform applications.
lemma integral_firstApplication {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) :
    ∫ a, g (a 0) ∂(Measure.pi fun _ : Fin 1 => firmLaw) = ∫ x, g x ∂firmLaw := by
  have h := (measurePreserving_eval (fun _ : Fin 1 => firmLaw) 0)
  exact h.integral_comp' (f := MeasurableEquiv.funUnique (Fin 1) ℝ) g

-- The tail of a Poisson law: no arrival has probability `e^{-r}`.
lemma poissonMeasure_real_pos (r : ℝ≥0) :
    (poissonMeasure r).real {n | 0 < n} = 1 - Real.exp (-(r : ℝ)) := by
  have hc : {n : ℕ | 0 < n} = {0}ᶜ := by
    ext n
    simp [Nat.pos_iff_ne_zero]
  rw [hc, measureReal_compl (measurableSet_singleton 0), probReal_univ,
    poissonMeasure_real_singleton]
  simp

-- A uniformly chosen applicant among `n + 1` is a given one with probability `1 / (n + 1)`.
lemma uniformOn_real_singleton (n : ℕ) :
    (uniformOn (univ : Set (Fin (n + 1)))).real {(0 : Fin (n + 1))} = 1 / ((n : ℝ) + 1) := by
  rw [measureReal_def, uniformOn_univ, Measure.count_singleton, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  push_cast
  simp

-- The expected value of `1 / (n + 1)` under the Poisson law of mean `r > 0`.
lemma integral_inv_succ_poissonMeasure (r : ℝ≥0) (hr : 0 < r) :
    ∫ n : ℕ, 1 / ((n : ℝ) + 1) ∂poissonMeasure r = (1 - Real.exp (-(r : ℝ))) / r := by
  have hr' : (0 : ℝ) < r := hr
  rw [integral_poissonMeasure]
  have hexp : HasSum (fun n : ℕ => (r : ℝ) ^ n / (n.factorial : ℝ)) (Real.exp r) := by
    have := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (r : ℝ)
    rwa [← Real.exp_eq_exp_ℝ] at this
  have hshift : HasSum (fun n : ℕ => (r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ))
      (Real.exp r - 1) := by
    have := (hasSum_nat_add_iff' 1).2 hexp
    simpa using this
  have hterm : ∀ n : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ n / (n.factorial : ℝ)) •
      (1 / ((n : ℝ) + 1)) =
      Real.exp (-(r : ℝ)) / r * ((r : ℝ) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
    intro n
    rw [smul_eq_mul, Nat.factorial_succ, Nat.cast_mul, pow_succ]
    push_cast
    field_simp
  simp_rw [hterm]
  rw [(hshift.mul_left (Real.exp (-(r : ℝ)) / r)).tsum_eq]
  rw [Real.exp_neg]
  field_simp

theorem isDirectedSearchMarket_market : IsDirectedSearchMarket b 1 (market b hb) where
  worker_population := rfl
  firm_population := rfl
  measurable_wages := measurable_const
  applications_to_firms := by
    intro σ
    have h := (measurePreserving_eval (fun _ : Fin 1 => firmLaw) 0).quasiMeasurePreserving.ae
      (ae_restrict_mem measurableSet_Icc)
    filter_upwards [h] with a ha
    refine ⟨fun k => ?_, Function.injective_of_subsingleton a⟩
    rw [Subsingleton.elim k 0]
    exact ha
  anonymous_strategy := by
    intro σ e _ he _ hpres
    change Measure.pi (fun _ => firmLaw) = (Measure.pi fun _ => firmLaw).map (fun a k => e (a k))
    rw [Measure.pi_map_pi (fun _ => he.aemeasurable)]
    congr 1
    funext k
    exact hpres.map_eq.symm
  wage_portfolio_response := by
    intro σ τ hσ hτ hst
    change (Measure.pi fun _ => firmLaw).map (fun a k => σ (a k)) =
      (Measure.pi fun _ => firmLaw).map (fun a k => τ (a k))
    rw [Measure.pi_map_pi (fun _ => hσ.aemeasurable), Measure.pi_map_pi (fun _ => hτ.aemeasurable)]
    congr 1
    funext k
    exact hst
  integrable_queues := by
    change Integrable (fun _ => ((b.toNNReal : ℝ≥0) : ℝ)) firmLaw
    exact integrable_const _
  application_flow := by
    intro s hs
    change ∫ f in s, ((b.toNNReal : ℝ≥0) : ℝ) ∂firmLaw =
      b * ∫ a, (∑ k : Fin 1, s.indicator (fun _ => (1 : ℝ)) (a k)) ∂(Measure.pi fun _ => firmLaw)
    simp only [Fin.sum_univ_one]
    rw [integral_firstApplication (g := s.indicator (fun _ => (1 : ℝ))), setIntegral_const,
      integral_indicator_const _ hs, Real.coe_toNNReal b hb.le, smul_eq_mul, smul_eq_mul, mul_one,
      mul_comm]
  measurable_profiles := by
    intro s hs
    change Measurable fun w => Measure.dirac (profileAt w) s
    simp_rw [Measure.dirac_apply' _ hs]
    refine (measurable_one.indicator hs).comp ?_
    exact (measurable_pi_iff.2 fun _ => measurable_id).prodMk measurable_const
  marked_application_flow := by
    intro s hs
    have hmeas : Measurable fun x : ℝ => s.indicator (fun _ => (1 : ℝ)) (x, profileAt 0) :=
      (measurable_one.indicator hs).comp (measurable_id.prodMk measurable_const)
    change b * (∫ a, (∑ k : Fin 1,
        s.indicator (fun _ => (1 : ℝ)) (a k, (fun _ => (0 : unitInterval)), k))
          ∂(Measure.pi fun _ => firmLaw)) =
      ∫ f, ((b.toNNReal : ℝ≥0) : ℝ) *
        (∫ t, s.indicator (fun _ => (1 : ℝ)) (f, t) ∂Measure.dirac (profileAt 0)) ∂firmLaw
    simp only [Fin.sum_univ_one, Real.coe_toNNReal b hb.le]
    rw [integral_firstApplication (g := fun x => s.indicator (fun _ => (1 : ℝ))
      (x, profileAt 0)), integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun f => ?_)
    dsimp only
    rw [integral_dirac]
  poisson_arrivals := fun _ _ => HasLaw.id
  uniform_selection := fun _ => rfl
  applicant_probability := by
    intro w _
    change (applicantProb b hb : ℝ) = (poissonMeasure b.toNNReal).real {n | 0 < n}
    rw [poissonMeasure_real_pos, Real.coe_toNNReal b hb.le]
    rfl
  applicant_formula := by
    intro w _
    change (applicantProb b hb : ℝ) = 1 - Real.exp (-((b.toNNReal : ℝ≥0) : ℝ))
    rw [Real.coe_toNNReal b hb.le]
    rfl
  tagged_offer_probability := by
    intro w _
    change (offerProb b hb : ℝ) = ∫ n : ℕ, (uniformOn (univ : Set (Fin (n + 1)))).real
      {(0 : Fin (n + 1))} ∂poissonMeasure b.toNNReal
    simp_rw [uniformOn_real_singleton]
    rw [integral_inv_succ_poissonMeasure _ (Real.toNNReal_pos.2 hb), Real.coe_toNNReal b hb.le]
    rfl
  offer_formula := by
    intro w _
    change (offerProb b hb : ℝ) = if b.toNNReal = 0 then 1
      else (1 - Real.exp (-((b.toNNReal : ℝ≥0) : ℝ))) / ((b.toNNReal : ℝ≥0) : ℝ)
    have hne : b.toNNReal ≠ 0 := (Real.toNNReal_pos.2 hb).ne'
    simp only [hne, ↓reduceIte, Real.coe_toNNReal b hb.le]
    rfl
  offer_laws := by
    intro a _ k
    exact ⟨(measurable_pi_apply k).aemeasurable,
      (measurePreserving_eval (fun _ : Fin 1 => bernoulliMeasure true false (offerProb b hb))
        k).map_eq⟩
  independent_offers := by
    intro a _
    exact iIndepFun_pi (X := fun _ (x : Bool) => x) (fun _ => aemeasurable_id)
  highest_wage_acceptance := fun _ _ => rfl
  match_output := rfl
  worker_payoff := fun _ => rfl
  firm_payoff := fun _ => rfl
  expected_utility := fun _ _ => rfl
  ordered_utility_formula := by
    intro a _ _
    have hfilter : Finset.univ.filter (fun l : Fin 1 => (0 : Fin 1) < l) = ∅ := by
      ext l
      simp [Subsingleton.elim l 0]
    change ∫ o, (∫ k, ((a k : unitInterval) : ℝ) ∂uniformOn (bestOffers 1 a o)) ∂offerLaw b hb =
      ∑ k : Fin 1, (offerProb b hb : ℝ) * (a k : ℝ) *
        ∏ l ∈ Finset.univ.filter (fun l : Fin 1 => k < l), (1 - (offerProb b hb : ℝ))
    rw [Fin.sum_univ_one, hfilter, Finset.prod_empty, mul_one]
    have hpres := measurePreserving_funUnique
      (bernoulliMeasure true false (offerProb b hb)) (Fin 1)
    change ∫ o, (∫ k, ((a k : unitInterval) : ℝ) ∂uniformOn (bestOffers 1 a o))
      ∂(Measure.pi fun _ : Fin 1 => bernoulliMeasure true false (offerProb b hb)) = _
    refine (hpres.symm.integral_comp' (fun o =>
      ∫ k, ((a k : unitInterval) : ℝ) ∂uniformOn (bestOffers 1 a o))).symm.trans ?_
    rw [integral_bernoulliMeasure]
    have htrue : bestOffers 1 a ((MeasurableEquiv.funUnique (Fin 1) Bool).symm true) = univ := by
      ext k
      simp [bestOffers, Subsingleton.elim k 0]
    have hfalse : bestOffers 1 a ((MeasurableEquiv.funUnique (Fin 1) Bool).symm false) = ∅ := by
      ext k
      simp [bestOffers]
    rw [htrue, hfalse, uniformOn_empty_meas, integral_zero_measure]
    rw [integral_fintype Integrable.of_finite]
    simp [uniformOn_univ, measureReal_def]
  applicant_profile_support := by
    intro w hw
    change ∀ᵐ t ∂Measure.dirac (profileAt w), t.1 t.2 = w ∧ ∀ k, t.1 k ∈ postedWages 1 (market b hb)
    rw [ae_dirac_eq]
    exact ⟨rfl, fun _ => hw⟩
  chosen_applicant_law := by
    intro w _ s hs
    change ((Measure.dirac (profileAt w)).prod (taggedOfferLaw b hb)).real s =
      ∫ t, (otherOfferLaw 1 (market b hb) t).real {o | (t, o) ∈ s} ∂Measure.dirac (profileAt w)
    rw [integral_dirac, Measure.dirac_prod, measureReal_def, measureReal_def,
      Measure.map_apply measurable_prodMk_left hs]
    rfl
  rejection_probability := by
    intro w _
    have hempty : ∀ t : ApplicationProfile 1 × (Fin 1 → Bool),
        {k : Fin 1 | k ≠ t.1.2} = ∅ := fun t =>
      Set.eq_empty_of_forall_notMem fun k hk => hk (Subsingleton.elim _ _)
    change ((0 : unitInterval) : ℝ) = ∫ t, (uniformOn (bestOffers 1 t.1.1 t.2)).real
      {k | k ≠ t.1.2} ∂((Measure.dirac (profileAt w)).prod (taggedOfferLaw b hb))
    simp [hempty]
  profit_formula := fun _ _ => rfl

-- The type of directed search markets with one application per worker is inhabited.
example : Nonempty (DirectedSearchMarket b hb 1 le_rfl).1 := by
  rw [(DirectedSearchMarket b hb 1 le_rfl).2]
  exact ⟨⟨market b hb, isDirectedSearchMarket_market b hb⟩⟩

end OneApplication

end DomainsTest.Economics.Labor.DirectedSearchMarket
