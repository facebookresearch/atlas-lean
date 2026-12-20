/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AcceptanceCurse
import MathlibExt.MeasureTheory.Integral.ProductsOfIntegralsIdentity
import Mathlib.Data.Fin.Tuple.Take
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Optimal acceptance follows a reservation signal

In the marriage market with noisy signals of H. Chade, "Matching with noise and the acceptance
curse", *Journal of Economic Theory* 129(1) (2006), 81–113, let the women follow a stationary
strategy profile. Then the man's functional equation has a unique nonnegative bounded solution,
and, when the women accept a set of positive measure of signals for a set of positive measure of
their types, every type of man has an optimal policy that accepts exactly the signals above a
threshold (`reservationSignal_optimal`, Proposition 1 of the paper).

No contraction and no continuity of the marriage payoff in the signal are used. For each type,
the continuation value of every solution of the functional equation is the unique root `c` of
`(1 - β) c = ∫ a max (γ - β c) 0 m`, which the intermediate value theorem provides. Optimality is
a verification over finite horizons: each period's payoff plus the discounted continuation value
of the meetings still to come is at most the value before, with equality for the
reservation-signal policy. The marriage payoff strictly increases with the signal, by the
integral identity
`MathlibExt.Economics.IntegralIdentityWanted.integral_identity_products_of_integrals`
and the strict monotone likelihood ratio property of the signal.

The helper `nonempty_bellmanValues` gives the men's optimal values against every profile of the
women, as `BellmanValues` records them.
-/

@[expose] public section

namespace Domains.Economics.MarriageMarketWithNoisySignals

open MeasureTheory Set

noncomputable section

/-! ### Measurable versions of the acceptance quantities -/

-- An integral over the types, weighted by a measurable function, agrees on the signals with a
-- measurable function of the signal.
private theorem exists_measurable_integral (P : Population) {w : ℝ → ℝ} (hw : Measurable w) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ θ ∈ P.signals,
      ∫ x in P.types, w x * (P.signalDensity θ x * P.density x) = g θ := by
  classical
  set R : Set (ℝ × ℝ) := P.signals ×ˢ P.types with hR
  have hd : Measurable
      (R.piecewise (fun z : ℝ × ℝ => P.signalDensity z.1 z.2 * P.density z.2) 0) :=
    ContinuousOn.measurable_piecewise (show ContinuousOn
      (fun z : ℝ × ℝ => P.signalDensity z.1 z.2 * P.density z.2) R from
      P.signal_continuous.mul (P.density_continuous.comp continuousOn_snd
        fun z (hz : z ∈ R) => hz.2)) continuousOn_const
      (measurableSet_Icc.prod measurableSet_Icc)
  have hF : StronglyMeasurable fun z : ℝ × ℝ =>
      w z.2 * R.piecewise (fun z : ℝ × ℝ => P.signalDensity z.1 z.2 * P.density z.2) 0 z :=
    ((hw.comp measurable_snd).mul hd).stronglyMeasurable
  refine ⟨fun θ => ∫ x in P.types,
    w x * R.piecewise (fun z : ℝ × ℝ => P.signalDensity z.1 z.2 * P.density z.2) 0 (θ, x),
    (hF.integral_prod_right' (ν := volume.restrict P.types)).measurable, fun θ hθ => ?_⟩
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  have hmem : (θ, x) ∈ R := ⟨hθ, hx⟩
  simp only [Set.piecewise, hmem, ite_true]

-- The acceptance probability, as a function of the signal, agrees on the signals with a
-- measurable function.
private theorem exists_measurable_acceptanceProbability (partner own : Population)
    (σ : StationaryProfile) {y : ℝ} (hy : y ∈ own.types) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ θ ∈ partner.signals,
      acceptanceProbability partner own σ θ y = g θ := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_measurable_integral partner
    (measurable_partnerAcceptance own σ hy)
  obtain ⟨g₀, hg₀, e₀⟩ := exists_measurable_integral partner (w := fun _ => 1) measurable_const
  refine ⟨fun θ => g₁ θ / g₀ θ, hg₁.div hg₀, fun θ hθ => ?_⟩
  have hm : partner.marginal θ = g₀ θ := by
    rw [← e₀ θ hθ, Population.marginal]
    simp only [one_mul]
  change _ = g₁ θ / g₀ θ
  rw [← e₁ θ hθ, ← hm, acceptanceProbability, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [Population.posterior]
  ring

-- So does the expected payoff of an accepted match.
private theorem exists_measurable_acceptedPayoff (partner own : Population) (β : ℝ)
    (σ : StationaryProfile) {y : ℝ} (hy : y ∈ own.types) :
    ∃ g : ℝ → ℝ, Measurable g ∧ ∀ θ ∈ partner.signals,
      acceptedPayoff partner own β σ θ y = g θ := by
  obtain ⟨g₁, hg₁, e₁⟩ := exists_measurable_integral partner
    (w := fun x => x / (1 - β) * partnerAcceptance own σ x y)
    ((measurable_id.div_const _).mul (measurable_partnerAcceptance own σ hy))
  obtain ⟨g₀, hg₀, e₀⟩ := exists_measurable_integral partner (w := fun _ => 1) measurable_const
  refine ⟨fun θ => g₁ θ / g₀ θ, hg₁.div hg₀, fun θ hθ => ?_⟩
  have hm : partner.marginal θ = g₀ θ := by
    rw [← e₀ θ hθ, Population.marginal]
    simp only [one_mul]
  change _ = g₁ θ / g₀ θ
  rw [← e₁ θ hθ, ← hm, acceptedPayoff, ← integral_div]
  refine setIntegral_congr_fun measurableSet_Icc fun x _ => ?_
  simp only [Population.posterior]
  ring

/-! ### Bounds -/

section Bounds

variable (partner own : Population) (σ : StationaryProfile) {β : ℝ} {θ y : ℝ}

private theorem acceptanceProbability_le_one (hθ : θ ∈ partner.signals) (hy : y ∈ own.types) :
    acceptanceProbability partner own σ θ y ≤ 1 := by
  rw [← Population.integral_posterior partner hθ]
  exact setIntegral_mono_on (integrableOn_acceptance' partner own σ hy hθ)
    (Population.posterior_integrableOn partner hθ) measurableSet_Icc fun x hx =>
      mul_le_of_le_one_left (Population.posterior_pos partner hx hθ).le
        (partnerAcceptance_le_one own σ hy x)

-- The accepted payoff is at most `x̄ / (1 - β)` times the acceptance probability.
private theorem acceptedPayoff_le (hβ : β < 1) (hθ : θ ∈ partner.signals) (hy : y ∈ own.types) :
    acceptedPayoff partner own β σ θ y ≤
      partner.typeUpper / (1 - β) * acceptanceProbability partner own σ θ y := by
  rw [acceptanceProbability, ← integral_const_mul]
  refine setIntegral_mono_on
    (integrableOn_acceptance partner own σ hy hθ (continuous_id.div_const _).continuousOn)
    ((integrableOn_acceptance' partner own σ hy hθ).const_mul _) measurableSet_Icc fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.2 (by linarith))
    (mul_nonneg (partnerAcceptance_nonneg own σ hy x) (Population.posterior_pos partner hx hθ).le)

-- The acceptance probability times the marriage payoff is the accepted payoff.
private theorem mul_marriagePayoff (hβ : β < 1) (hθ : θ ∈ partner.signals)
    (hy : y ∈ own.types) :
    acceptanceProbability partner own σ θ y * marriagePayoff partner own β σ θ y =
      acceptedPayoff partner own β σ θ y := by
  rw [marriagePayoff_eq]
  split_ifs with h0
  · have h1 := acceptedPayoff_le partner own σ hβ hθ hy
    have h2 := acceptedPayoff_nonneg partner own hβ σ hθ hy
    rw [h0, mul_zero] at h1
    rw [h0, zero_mul]
    linarith
  · field_simp

end Bounds

/-! ### The man's value of search -/

section Value

variable (p : Market) (W : StationaryProfile) (y : ℝ)

-- The acceptance probability, set to zero off the signals.
private def accM : ℝ → ℝ :=
  p.women.signals.indicator fun θ => acceptanceProbability p.women p.men W θ y

-- The accepted payoff, set to zero off the signals.
private def payM : ℝ → ℝ :=
  p.women.signals.indicator fun θ => acceptedPayoff p.women p.men p.discount W θ y

variable {p W y}

private theorem accM_of_mem {θ : ℝ} (hθ : θ ∈ p.women.signals) :
    accM p W y θ = acceptanceProbability p.women p.men W θ y :=
  Set.indicator_of_mem hθ _

private theorem payM_of_mem {θ : ℝ} (hθ : θ ∈ p.women.signals) :
    payM p W y θ = acceptedPayoff p.women p.men p.discount W θ y :=
  Set.indicator_of_mem hθ _

private theorem measurable_accM (hy : y ∈ p.men.types) : Measurable (accM p W y) := by
  obtain ⟨g, hg, e⟩ := exists_measurable_acceptanceProbability p.women p.men W hy
  have : accM p W y = p.women.signals.indicator g := by
    funext θ
    by_cases hθ : θ ∈ p.women.signals
    · rw [accM_of_mem hθ, Set.indicator_of_mem hθ, e θ hθ]
    · rw [accM, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ]
  rw [this]
  exact hg.indicator measurableSet_Icc

private theorem measurable_payM (hy : y ∈ p.men.types) : Measurable (payM p W y) := by
  obtain ⟨g, hg, e⟩ := exists_measurable_acceptedPayoff p.women p.men p.discount W hy
  have : payM p W y = p.women.signals.indicator g := by
    funext θ
    by_cases hθ : θ ∈ p.women.signals
    · rw [payM_of_mem hθ, Set.indicator_of_mem hθ, e θ hθ]
    · rw [payM, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ]
  rw [this]
  exact hg.indicator measurableSet_Icc

private theorem accM_mem (hy : y ∈ p.men.types) (θ : ℝ) : accM p W y θ ∈ Icc (0 : ℝ) 1 := by
  by_cases hθ : θ ∈ p.women.signals
  · rw [accM_of_mem hθ]
    exact ⟨acceptanceProbability_nonneg _ _ W hθ hy, acceptanceProbability_le_one _ _ W hθ hy⟩
  · rw [accM, Set.indicator_of_notMem hθ]
    exact ⟨le_rfl, zero_le_one⟩

-- The bound `x̄ / (1 - β)` on the accepted payoff.
private def payBound (p : Market) : ℝ := p.women.typeUpper / (1 - p.discount)

private theorem payBound_pos (p : Market) : 0 < payBound p :=
  div_pos (p.women.type_pos.trans p.women.type_lt) (by linarith [p.discount_lt_one])

private theorem payM_mem (hy : y ∈ p.men.types) (θ : ℝ) :
    payM p W y θ ∈ Icc 0 (payBound p * accM p W y θ) := by
  by_cases hθ : θ ∈ p.women.signals
  · rw [payM_of_mem hθ, accM_of_mem hθ]
    exact ⟨acceptedPayoff_nonneg _ _ p.discount_lt_one W hθ hy,
      acceptedPayoff_le _ _ W p.discount_lt_one hθ hy⟩
  · rw [payM, accM, Set.indicator_of_notMem hθ, Set.indicator_of_notMem hθ, mul_zero]
    exact ⟨le_rfl, le_rfl⟩

private theorem integrableOn_marginal (P : Population) : IntegrableOn P.marginal P.signals := by
  by_contra hne
  have := Population.integral_marginal P
  rw [integral_undef hne] at this
  exact zero_ne_one this

private theorem marginal_nonneg (P : Population) {θ : ℝ} (hθ : θ ∈ P.signals) :
    0 ≤ P.marginal θ :=
  (Population.marginal_pos P hθ).le

-- The gain from the option to marry at the signal `θ`, when the continuation value is `c`.
private def gain (c θ : ℝ) : ℝ := max (payM p W y θ - p.discount * c * accM p W y θ) 0

private theorem measurable_gain (hy : y ∈ p.men.types) (c : ℝ) : Measurable (gain (p := p)
    (W := W) (y := y) c) :=
  ((measurable_payM hy).sub (measurable_const.mul (measurable_accM hy))).max measurable_const

private theorem gain_nonneg (c θ : ℝ) : 0 ≤ gain (p := p) (W := W) (y := y) c θ := le_max_right _ _

private theorem gain_le (hy : y ∈ p.men.types) {c : ℝ} (hc : 0 ≤ c) (θ : ℝ) :
    gain (p := p) (W := W) (y := y) c θ ≤ payBound p := by
  have h1 := payM_mem (W := W) hy θ
  have h2 := accM_mem (W := W) hy θ
  have hβ := p.discount_pos
  have : payBound p * accM p W y θ ≤ payBound p :=
    mul_le_of_le_one_right (payBound_pos p).le h2.2
  unfold gain
  refine max_le ?_ (payBound_pos p).le
  linarith [h1.2, mul_nonneg (mul_nonneg hβ.le hc) h2.1]

-- The gain falls with the continuation value, by at most `β` per unit.
private theorem gain_anti (hy : y ∈ p.men.types) {c c' : ℝ} (hcc' : c ≤ c') (θ : ℝ) :
    gain (p := p) (W := W) (y := y) c' θ ≤ gain (p := p) (W := W) (y := y) c θ := by
  have h2 := accM_mem (W := W) hy θ
  have hβ := p.discount_pos
  unfold gain
  refine max_le_max ?_ le_rfl
  nlinarith [mul_nonneg (mul_nonneg hβ.le (sub_nonneg.2 hcc')) h2.1]

private theorem gain_lipschitz (hy : y ∈ p.men.types) (c c' : ℝ) (θ : ℝ) :
    |gain (p := p) (W := W) (y := y) c θ - gain (p := p) (W := W) (y := y) c' θ| ≤
      p.discount * |c - c'| := by
  have h2 := accM_mem (W := W) hy θ
  have hβ := p.discount_pos
  unfold gain
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [show payM p W y θ - p.discount * c * accM p W y θ -
      (payM p W y θ - p.discount * c' * accM p W y θ) =
      p.discount * accM p W y θ * (c' - c) by ring, abs_mul, abs_mul,
    abs_of_pos hβ, abs_of_nonneg h2.1, abs_sub_comm c' c]
  nlinarith [mul_nonneg (mul_nonneg hβ.le (abs_nonneg (c - c'))) (sub_nonneg.2 h2.2)]

private theorem integrable_gain_mul (hy : y ∈ p.men.types) (c : ℝ) :
    IntegrableOn (fun θ => gain (p := p) (W := W) (y := y) c θ * p.women.marginal θ)
      p.women.signals := by
  have hb : ∀ θ, ‖gain (p := p) (W := W) (y := y) c θ‖ ≤
      max (payBound p) (p.discount * |c|) + payBound p := fun θ => by
    rw [Real.norm_eq_abs, abs_of_nonneg (gain_nonneg c θ)]
    have h1 := gain_lipschitz (W := W) hy c 0 θ
    have h0 := gain_le (W := W) hy le_rfl θ
    rw [sub_zero, abs_le] at h1
    have := le_max_right (payBound p) (p.discount * |c|)
    linarith [h1.2]
  exact Integrable.bdd_mul (integrableOn_marginal p.women)
    (measurable_gain hy c).aestronglyMeasurable (ae_of_all _ hb)

-- The expected gain `G(c) = ∫ gain(c, θ) m(θ) dθ`.
private def expectedGain (c : ℝ) : ℝ :=
  ∫ θ in p.women.signals, gain (p := p) (W := W) (y := y) c θ * p.women.marginal θ

private theorem expectedGain_nonneg (c : ℝ) : 0 ≤ expectedGain (p := p) (W := W) (y := y) c :=
  setIntegral_nonneg measurableSet_Icc fun θ hθ =>
    mul_nonneg (gain_nonneg c θ) (marginal_nonneg p.women hθ)

private theorem expectedGain_anti (hy : y ∈ p.men.types) {c c' : ℝ} (hcc' : c ≤ c') :
    expectedGain (p := p) (W := W) (y := y) c' ≤ expectedGain (p := p) (W := W) (y := y) c :=
  setIntegral_mono_on (integrable_gain_mul hy c') (integrable_gain_mul hy c) measurableSet_Icc
    fun θ hθ => mul_le_mul_of_nonneg_right (gain_anti hy hcc' θ) (marginal_nonneg p.women hθ)

private theorem expectedGain_lipschitz (hy : y ∈ p.men.types) (c c' : ℝ) :
    |expectedGain (p := p) (W := W) (y := y) c - expectedGain (p := p) (W := W) (y := y) c'| ≤
      p.discount * |c - c'| := by
  unfold expectedGain
  rw [← integral_sub (integrable_gain_mul hy c) (integrable_gain_mul hy c')]
  refine (abs_integral_le_integral_abs).trans ?_
  calc ∫ θ in p.women.signals, |gain c θ * p.women.marginal θ - gain c' θ * p.women.marginal θ|
      ≤ ∫ θ in p.women.signals, p.discount * |c - c'| * p.women.marginal θ := by
        refine setIntegral_mono_on ((integrable_gain_mul hy c).sub
          (integrable_gain_mul hy c')).abs ((integrableOn_marginal p.women).const_mul _)
          measurableSet_Icc fun θ hθ => ?_
        rw [← sub_mul, abs_mul, abs_of_nonneg (marginal_nonneg p.women hθ)]
        exact mul_le_mul_of_nonneg_right (gain_lipschitz hy c c' θ) (marginal_nonneg p.women hθ)
    _ = p.discount * |c - c'| := by
        rw [integral_const_mul, Population.integral_marginal, mul_one]

private theorem continuous_expectedGain (hy : y ∈ p.men.types) :
    Continuous (expectedGain (p := p) (W := W) (y := y)) := by
  refine Metric.continuous_iff.2 fun c ε hε => ⟨ε, hε, fun c' hc' => ?_⟩
  rw [Real.dist_eq] at hc' ⊢
  have := expectedGain_lipschitz (W := W) hy c' c
  have hβ := p.discount_lt_one
  have hβ' := p.discount_pos
  nlinarith [abs_nonneg (c' - c)]

-- The continuation value solves `(1 - β) c = G(c)`, which has exactly one root.
private theorem exists_root (hy : y ∈ p.men.types) :
    ∃ c, 0 ≤ c ∧ (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c := by
  have hβ := p.discount_lt_one
  set c₁ := expectedGain (p := p) (W := W) (y := y) 0 / (1 - p.discount)
  have hc₁ : 0 ≤ c₁ := div_nonneg (expectedGain_nonneg 0) (by linarith)
  have hcont : ContinuousOn (fun c => (1 - p.discount) * c -
      expectedGain (p := p) (W := W) (y := y) c) (Icc 0 c₁) :=
    ((continuous_const.mul continuous_id).sub (continuous_expectedGain hy)).continuousOn
  have h0 : (0 : ℝ) ∈ Icc ((1 - p.discount) * 0 - expectedGain (p := p) (W := W) (y := y) 0)
      ((1 - p.discount) * c₁ - expectedGain (p := p) (W := W) (y := y) c₁) := by
    constructor
    · simpa using expectedGain_nonneg (p := p) (W := W) (y := y) 0
    · have := expectedGain_anti (W := W) hy hc₁
      have e : (1 - p.discount) * c₁ = expectedGain (p := p) (W := W) (y := y) 0 := by
        simp only [c₁]
        field_simp
      linarith
  obtain ⟨c, hc, hroot⟩ := intermediate_value_Icc hc₁ hcont h0
  exact ⟨c, hc.1, by simp only at hroot; linarith⟩

private theorem root_unique (hy : y ∈ p.men.types) {c c' : ℝ}
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c)
    (hc' : (1 - p.discount) * c' = expectedGain (p := p) (W := W) (y := y) c') : c = c' := by
  have hβ := p.discount_lt_one
  rcases lt_trichotomy c c' with h | h | h
  · have := expectedGain_anti (W := W) hy h.le
    nlinarith
  · exact h
  · have := expectedGain_anti (W := W) hy h.le
    nlinarith

end Value


/-! ### The man's functional equation -/

section FunctionalEquation

variable {p : Market} {W : StationaryProfile} {y : ℝ}

-- At a signal, the right side of the functional equation with continuation value `c` is
-- `β c` plus the gain from the option to marry.
private theorem max_eq_add_gain (hy : y ∈ p.men.types) {θ : ℝ} (hθ : θ ∈ p.women.signals)
    (c : ℝ) :
    max (acceptanceProbability p.women p.men W θ y *
        marriagePayoff p.women p.men p.discount W θ y +
        (1 - acceptanceProbability p.women p.men W θ y) * p.discount * c) (p.discount * c) =
      p.discount * c + gain (p := p) (W := W) (y := y) c θ := by
  rw [mul_marriagePayoff _ _ W p.discount_lt_one hθ hy, gain, payM_of_mem hθ, accM_of_mem hθ,
    ← max_add_add_left, add_zero]
  congr 1
  ring

-- Every solution of the functional equation has a continuation value that solves
-- `(1 - β) c = G(c)`.
private theorem root_of_solution (hy : y ∈ p.men.types) {v : ℝ → ℝ → ℝ}
    (hv : ∀ θ ∈ p.women.signals, v θ y = max
      (acceptanceProbability p.women p.men W θ y *
          marriagePayoff p.women p.men p.discount W θ y +
        (1 - acceptanceProbability p.women p.men W θ y) * p.discount *
          ∫ s in p.women.signals, v s y * p.women.marginal s)
      (p.discount * ∫ s in p.women.signals, v s y * p.women.marginal s)) :
    (1 - p.discount) * (∫ s in p.women.signals, v s y * p.women.marginal s) =
      expectedGain (p := p) (W := W) (y := y)
        (∫ s in p.women.signals, v s y * p.women.marginal s) := by
  set c := ∫ s in p.women.signals, v s y * p.women.marginal s with hc
  have e : ∫ s in p.women.signals, v s y * p.women.marginal s =
      ∫ s in p.women.signals, (p.discount * c * p.women.marginal s +
        gain (p := p) (W := W) (y := y) c s * p.women.marginal s) :=
    setIntegral_congr_fun measurableSet_Icc fun s hs => by
      rw [hv s hs, max_eq_add_gain hy hs]
      ring
  have e2 := e
  rw [integral_add ((integrableOn_marginal p.women).const_mul _) (integrable_gain_mul hy c),
    integral_const_mul, Population.integral_marginal, ← hc] at e2
  unfold expectedGain
  linarith

end FunctionalEquation

/-! ### Positivity of acceptance -/

section Positivity

variable {p : Market} {W : StationaryProfile} {y : ℝ}

-- The partner accepts with positive probability exactly when its acceptance set has positive
-- measure.
private theorem partnerAcceptance_pos (hy : y ∈ p.men.types) {x : ℝ}
    (hx : 0 < volume (acceptanceSet p.men W x)) : 0 < partnerAcceptance p.men W x y := by
  have hsub : acceptanceSet p.men W x ⊆ p.men.signals := fun r hr => hr.1
  have hint : IntegrableOn (fun r => p.men.signalDensity r y) (acceptanceSet p.men W x) :=
    ((Population.signalDensity_continuousOn_fst p.men hy).integrableOn_compact
      (Population.signals_compact p.men)).mono_set hsub
  have hAm : MeasurableSet (acceptanceSet p.men W x) := measurableSet_Icc.inter
    ((W.measurable (measurableSet_singleton true)).preimage measurable_prodMk_left)
  rw [partnerAcceptance, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_restrict_of_forall_mem hAm fun r hr => (p.men.signal_pos r hr.1 y hy).le) hint]
  refine hx.trans_le (measure_mono fun r hr => ⟨?_, hr⟩)
  exact (p.men.signal_pos r hr.1 y hy).ne'

-- The hypothesis of item 2: the women whose acceptance sets have positive measure form a set of
-- positive measure.
private def AcceptsSome (p : Market) (W : StationaryProfile) : Prop :=
  0 < volume {x ∈ p.women.types | 0 < volume (acceptanceSet p.men W x)}

-- Under it, the acceptance probability is positive at every signal.
private theorem acceptanceProbability_pos (hW : AcceptsSome p W) (hy : y ∈ p.men.types)
    {θ : ℝ} (hθ : θ ∈ p.women.signals) : 0 < acceptanceProbability p.women p.men W θ y := by
  rw [acceptanceProbability, setIntegral_pos_iff_support_of_nonneg_ae (s := p.women.types)
    (ae_restrict_of_forall_mem (measurableSet_Icc : MeasurableSet p.women.types) fun x hx =>
      mul_nonneg (partnerAcceptance_nonneg _ W hy x) (Population.posterior_pos _ hx hθ).le)
    (integrableOn_acceptance' _ _ W hy hθ)]
  refine hW.trans_le (measure_mono fun x hx => ⟨?_, hx.1⟩)
  exact (mul_pos (partnerAcceptance_pos hy hx.2) (Population.posterior_pos _ hx.1 hθ)).ne'

-- The accepted payoff is at least `x̲ / (1 - β)` times the acceptance probability.
private theorem le_acceptedPayoff (hy : y ∈ p.men.types) {θ : ℝ} (hθ : θ ∈ p.women.signals) :
    p.women.typeLower / (1 - p.discount) * acceptanceProbability p.women p.men W θ y ≤
      acceptedPayoff p.women p.men p.discount W θ y := by
  rw [acceptanceProbability, ← integral_const_mul]
  refine setIntegral_mono_on ((integrableOn_acceptance' _ _ W hy hθ).const_mul _)
    (integrableOn_acceptance _ _ W hy hθ (continuous_id.div_const _).continuousOn)
    measurableSet_Icc fun x hx => ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx.1
    (by linarith [p.discount_lt_one]))
    (mul_nonneg (partnerAcceptance_nonneg _ W hy x) (Population.posterior_pos _ hx hθ).le)

-- Under the hypothesis, the marriage payoff is positive.
private theorem marriagePayoff_pos (hW : AcceptsSome p W) (hy : y ∈ p.men.types) {θ : ℝ}
    (hθ : θ ∈ p.women.signals) : 0 < marriagePayoff p.women p.men p.discount W θ y := by
  have ha := acceptanceProbability_pos hW hy hθ
  simp only [marriagePayoff_eq, ha.ne', ↓reduceIte]
  rw [lt_div_iff₀ ha, zero_mul]
  exact (mul_pos (div_pos p.women.type_pos (by linarith [p.discount_lt_one])) ha).trans_le
    (le_acceptedPayoff hy hθ)

end Positivity

/-! ### The marriage payoff increases with the signal -/

private theorem div_one_sub_continuous' (β : ℝ) : Continuous fun x : ℝ => x / (1 - β) :=
  continuous_id.div_const _

section Increasing

variable {p : Market} {W : StationaryProfile} {y : ℝ}

-- The swap of the plane preserves Lebesgue measure.
private theorem volume_preimage_swap (S : Set (ℝ × ℝ)) (hS : MeasurableSet S) :
    volume (Prod.swap ⁻¹' S) = volume S := by
  rw [Measure.volume_eq_prod]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).measure_preimage hS.nullMeasurableSet

-- The set of pairs `s < t` of types where both partners accept with positive probability has
-- positive measure.
private theorem volume_pos_pairs (hW : AcceptsSome p W) (hy : y ∈ p.men.types) :
    0 < volume {q : ℝ × ℝ | q ∈ p.women.types ×ˢ p.women.types ∧ q.1 < q.2 ∧
      0 < partnerAcceptance p.men W q.1 y ∧ 0 < partnerAcceptance p.men W q.2 y} := by
  set E := {x ∈ p.women.types | 0 < partnerAcceptance p.men W x y} with hE
  have hEm : MeasurableSet E :=
    measurableSet_Icc.inter (measurableSet_lt measurable_const
      (measurable_partnerAcceptance _ W hy))
  have hEpos : 0 < volume E :=
    hW.trans_le (measure_mono fun x hx => ⟨hx.1, partnerAcceptance_pos hy hx.2⟩)
  set T := {q : ℝ × ℝ | q ∈ p.women.types ×ˢ p.women.types ∧ q.1 < q.2 ∧
      0 < partnerAcceptance p.men W q.1 y ∧ 0 < partnerAcceptance p.men W q.2 y}
  have hEE : E ×ˢ E ⊆ T ∪ Prod.swap ⁻¹' T ∪ {q | q.1 = q.2} := by
    intro q hq
    rcases lt_trichotomy q.1 q.2 with h | h | h
    · exact Or.inl (Or.inl ⟨⟨hq.1.1, hq.2.1⟩, h, hq.1.2, hq.2.2⟩)
    · exact Or.inr h
    · exact Or.inl (Or.inr ⟨⟨hq.2.1, hq.1.1⟩, h, hq.2.2, hq.1.2⟩)
  have hTm : MeasurableSet T :=
    ((measurableSet_Icc.prod measurableSet_Icc).inter
      ((measurableSet_lt measurable_fst measurable_snd).inter
        ((measurableSet_lt measurable_const ((measurable_partnerAcceptance _ W hy).comp
          measurable_fst)).inter (measurableSet_lt measurable_const
            ((measurable_partnerAcceptance _ W hy).comp measurable_snd)))))
  have hdiag : volume {q : ℝ × ℝ | q.1 = q.2} = 0 := by
    rw [Measure.volume_eq_prod]
    change (volume.prod volume) (Set.diagonal ℝ) = 0
    rw [Measure.prod_apply (measurableSet_diagonal (α := ℝ))]
    have : ∀ x : ℝ, Prod.mk x ⁻¹' Set.diagonal ℝ = {x} := fun x => by
      ext y
      simp [Set.diagonal, eq_comm]
    simp [this]
  by_contra hT
  push Not at hT
  have hT0 : volume T = 0 := le_antisymm hT zero_le
  have : volume (E ×ˢ E) = 0 := by
    refine measure_mono_null hEE (measure_union_null (measure_union_null hT0 ?_) hdiag)
    rw [volume_preimage_swap T hTm, hT0]
  rw [Measure.volume_eq_prod, Measure.prod_prod] at this
  exact (mul_eq_zero.1 this).elim hEpos.ne' hEpos.ne'

-- The strict likelihood ratio property of the posterior in the signal and the type.
private theorem posterior_mlr {θ θ' s t : ℝ} (hθ : θ ∈ p.women.signals)
    (hθ' : θ' ∈ p.women.signals) (hs : s ∈ p.women.types) (ht : t ∈ p.women.types)
    (hθθ' : θ < θ') (hst : s < t) :
    p.women.posterior s θ' * p.women.posterior t θ <
      p.women.posterior t θ' * p.women.posterior s θ := by
  have hm := Population.marginal_pos p.women hθ
  have hm' := Population.marginal_pos p.women hθ'
  have hmlr := p.women.strict_mlr θ hθ θ' hθ' s hs t ht hθθ' hst
  have hfs := p.women.density_pos s hs
  have hft := p.women.density_pos t ht
  simp only [Population.posterior]
  rw [div_mul_div_comm, div_mul_div_comm, div_lt_div_iff_of_pos_right (mul_pos hm' hm)]
  have := mul_lt_mul_of_pos_right hmlr (mul_pos hfs hft)
  nlinarith [this]

-- Under the hypothesis, the marriage payoff strictly increases with the signal.
private theorem marriagePayoff_strictMonoOn (hW : AcceptsSome p W) (hy : y ∈ p.men.types) :
    StrictMonoOn (fun θ => marriagePayoff p.women p.men p.discount W θ y) p.women.signals := by
  intro θ hθ θ' hθ' hθθ'
  set β := p.discount
  have hβ : 0 < 1 - β := by linarith [p.discount_lt_one]
  have ha := acceptanceProbability_pos hW hy hθ
  have ha' := acceptanceProbability_pos hW hy hθ'
  simp only [marriagePayoff_eq, ha.ne', ha'.ne', ↓reduceIte]
  rw [div_lt_div_iff₀ ha ha']
  set P := fun x => partnerAcceptance p.men W x y
  set k := fun x => p.women.posterior x θ
  set k' := fun x => p.women.posterior x θ'
  have e := MathlibExt.Economics.IntegralIdentityWanted.integral_identity_products_of_integrals
    p.women.typeLower p.women.typeUpper (fun x => x / (1 - β)) (fun x => P x * k' x)
    (fun x => P x * k x) (fun _ => 1) ((continuous_id.div_const _).integrableOn_Icc)
    (integrableOn_acceptance' _ _ W hy hθ') (integrableOn_acceptance' _ _ W hy hθ)
    (integrableOn_const measure_Icc_lt_top.ne)
    (integrableOn_acceptance _ _ W hy hθ' (continuous_id.div_const _).continuousOn)
    (integrableOn_acceptance _ _ W hy hθ (c := fun _ => 1) continuousOn_const)
    (integrableOn_acceptance _ _ W hy hθ (continuous_id.div_const _).continuousOn)
    ((integrableOn_acceptance' _ _ W hy hθ').congr_fun (fun x _ => (mul_one _).symm)
      measurableSet_Icc)
  have e1 : ∫ x in Icc p.women.typeLower p.women.typeUpper, (fun _ => (1 : ℝ)) x * (P x * k x)
      = acceptanceProbability p.women p.men W θ y := by
    simp only [one_mul]
    rfl
  have e2 : ∫ x in Icc p.women.typeLower p.women.typeUpper, P x * k' x * (fun _ => (1 : ℝ)) x
      = acceptanceProbability p.women p.men W θ' y := by
    simp only [mul_one]
    rfl
  rw [e1, e2] at e
  change acceptedPayoff p.women p.men β W θ' y * acceptanceProbability p.women p.men W θ y -
    acceptedPayoff p.women p.men β W θ y * acceptanceProbability p.women p.men W θ' y = _ at e
  -- The integrand over the triangle is nonnegative, and positive on a set of positive measure.
  set T := {q : ℝ × ℝ | q ∈ Icc p.women.typeLower p.women.typeUpper ×ˢ
    Icc p.women.typeLower p.women.typeUpper ∧ q.1 < q.2}
  set F := fun q : ℝ × ℝ => (q.1 / (1 - β) * (fun _ => (1 : ℝ)) q.2 -
    q.2 / (1 - β) * (fun _ => (1 : ℝ)) q.1) * (P q.1 * k' q.1 * (P q.2 * k q.2) -
      P q.2 * k' q.2 * (P q.1 * k q.1))
  have hFnn : ∀ q ∈ T, 0 ≤ F q := fun q hq => by
    have hmlr := posterior_mlr hθ hθ' hq.1.1 hq.1.2 hθθ' hq.2
    have hP1 := partnerAcceptance_nonneg p.men W hy q.1
    have hP2 := partnerAcceptance_nonneg p.men W hy q.2
    have hd : q.1 / (1 - β) ≤ q.2 / (1 - β) := div_le_div_of_nonneg_right hq.2.le hβ.le
    refine mul_nonneg_of_nonpos_of_nonpos (by simp only [mul_one]; linarith) ?_
    have : P q.1 * k' q.1 * (P q.2 * k q.2) - P q.2 * k' q.2 * (P q.1 * k q.1) =
        P q.1 * P q.2 * (k' q.1 * k q.2 - k' q.2 * k q.1) := by ring
    rw [this]
    exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hP1 hP2) (by linarith)
  have hTm : MeasurableSet T := (measurableSet_Icc.prod measurableSet_Icc).inter
    (measurableSet_lt measurable_fst measurable_snd)
  have hpos : 0 < ∫ q in T, F q := by
    have hFint : IntegrableOn F T := by
      set S := Icc p.women.typeLower p.women.typeUpper
      have hsq : ∀ {F₁ F₂ : ℝ → ℝ}, IntegrableOn F₁ S → IntegrableOn F₂ S →
          IntegrableOn (fun q : ℝ × ℝ => F₁ q.1 * F₂ q.2) (S ×ˢ S) := fun h₁ h₂ => by
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact Integrable.mul_prod (μ := volume.restrict S) (ν := volume.restrict S) h₁ h₂
      have hfg := integrableOn_acceptance _ _ W hy hθ' (div_one_sub_continuous' β).continuousOn
      have hfh := integrableOn_acceptance _ _ W hy hθ (div_one_sub_continuous' β).continuousOn
      have hg := integrableOn_acceptance' _ _ W hy hθ'
      have hh := integrableOn_acceptance' _ _ W hy hθ
      have hsum := (((hsq hfg hh).sub (hsq hfh hg)).sub (hsq hg hfh)).add (hsq hh hfg)
      refine (hsum.mono_set fun q (hq : q ∈ T) => hq.1).congr_fun (fun q _ => ?_) hTm
      simp only [F, P, k, k', Pi.add_apply, Pi.sub_apply]
      ring
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem hTm hFnn) hFint]
    refine (volume_pos_pairs hW hy).trans_le (measure_mono fun q hq => ⟨?_, ⟨hq.1, hq.2.1⟩⟩)
    have hmlr := posterior_mlr hθ hθ' hq.1.1 hq.1.2 hθθ' hq.2.1
    have hd : q.1 / (1 - β) < q.2 / (1 - β) := div_lt_div_of_pos_right hq.2.1 hβ
    have : F q = (q.1 / (1 - β) - q.2 / (1 - β)) *
        (P q.1 * P q.2 * (k' q.1 * k q.2 - k' q.2 * k q.1)) := by
      simp only [F]
      ring
    rw [Function.mem_support, this]
    exact (mul_pos_of_neg_of_neg (by linarith)
      (mul_neg_of_pos_of_neg (mul_pos hq.2.2.1 hq.2.2.2) (by linarith))).ne'
  have : ∫ q in T, F q = acceptedPayoff p.women p.men β W θ' y *
      acceptanceProbability p.women p.men W θ y -
      acceptedPayoff p.women p.men β W θ y * acceptanceProbability p.women p.men W θ' y := e.symm
  linarith

end Increasing


/-! ### The reservation signal -/

section Threshold

variable {p : Market} {W : StationaryProfile} {y : ℝ}

-- At a signal, the gain is the acceptance probability times the positive part of
-- `γ - β c`.
private theorem gain_eq (hy : y ∈ p.men.types) {θ : ℝ} (hθ : θ ∈ p.women.signals) (c : ℝ) :
    gain (p := p) (W := W) (y := y) c θ = max (acceptanceProbability p.women p.men W θ y *
      (marriagePayoff p.women p.men p.discount W θ y - p.discount * c)) 0 := by
  rw [gain, payM_of_mem hθ, accM_of_mem hθ, ← mul_marriagePayoff _ _ W p.discount_lt_one hθ hy]
  congr 1
  ring

-- If the gain vanishes at every signal but one, so does the expected gain.
private theorem expectedGain_eq_zero {c θ₀ : ℝ}
    (h : ∀ θ ∈ p.women.signals, θ ≠ θ₀ → gain (p := p) (W := W) (y := y) c θ = 0) :
    expectedGain (p := p) (W := W) (y := y) c = 0 := by
  refine setIntegral_eq_zero_of_ae_eq_zero ?_
  have hne : ∀ᵐ θ ∂(volume : Measure ℝ), θ ≠ θ₀ := by
    rw [ae_iff]
    simp
  refine hne.mono fun θ hθ hmem => ?_
  rw [h θ hmem hθ, zero_mul]

-- Under the hypothesis of item 2, the root `c` of `(1 - β) c = G(c)` gives a threshold
-- `θ̂ ∈ [θ̲, θ̄)` such that, at every other signal, `θ̂ ≤ θ` exactly when `β c ≤ γ(θ)`.
private theorem exists_threshold (hW : AcceptsSome p W) (hy : y ∈ p.men.types) {c : ℝ}
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c) :
    ∃ θhat ∈ Ico p.women.signalLower p.women.signalUpper, ∀ θ ∈ p.women.signals, θ ≠ θhat →
      (θhat ≤ θ ↔ p.discount * c ≤ marriagePayoff p.women p.men p.discount W θ y) := by
  have hβ := p.discount_lt_one
  have hβ' := p.discount_pos
  set A := {θ ∈ p.women.signals | p.discount * c ≤ marriagePayoff p.women p.men p.discount W θ y}
  have hlow : p.women.signalLower ∈ p.women.signals := ⟨le_rfl, p.women.signal_lt.le⟩
  have hup : p.women.signalUpper ∈ p.women.signals := ⟨p.women.signal_lt.le, le_rfl⟩
  -- below `βc` everywhere but at one signal, the gain vanishes there, so `c = 0`
  have hzero : ∀ θ₀, (∀ θ ∈ p.women.signals, θ ≠ θ₀ →
      marriagePayoff p.women p.men p.discount W θ y < p.discount * c) → c = 0 := by
    intro θ₀ h
    have hG : expectedGain (p := p) (W := W) (y := y) c = 0 :=
      expectedGain_eq_zero fun θ hθ hne => by
        rw [gain_eq hy hθ, max_eq_right]
        exact mul_nonpos_of_nonneg_of_nonpos (acceptanceProbability_pos hW hy hθ).le
          (by linarith [h θ hθ hne])
    rw [hG] at hc
    have : (1 - p.discount) ≠ 0 := by linarith
    exact (mul_eq_zero.1 hc).resolve_left this
  have hA : A.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have hc0 := hzero p.women.signalUpper fun θ hθ _ => by
      by_contra hle
      have : θ ∈ A := ⟨hθ, not_lt.1 hle⟩
      rw [hne] at this
      exact this
    have : p.women.signalLower ∈ A := ⟨hlow, by
      rw [hc0, mul_zero]
      exact (marriagePayoff_pos hW hy hlow).le⟩
    rw [hne] at this
    exact this
  have hbdd : BddBelow A := ⟨p.women.signalLower, fun θ hθ => hθ.1.1⟩
  refine ⟨sInf A, ⟨le_csInf hA fun θ hθ => hθ.1.1, ?_⟩, fun θ hθ hne => ⟨fun hle => ?_,
    fun hγ => csInf_le hbdd ⟨hθ, hγ⟩⟩⟩
  · -- the threshold is below the top signal
    by_contra hge
    push Not at hge
    have hc0 := hzero p.women.signalUpper fun θ hθ hne => by
      by_contra hle
      have h1 : sInf A ≤ θ := csInf_le hbdd ⟨hθ, not_lt.1 hle⟩
      exact hne (le_antisymm hθ.2 (hge.trans h1))
    have : p.women.signalLower ∈ A := ⟨hlow, by
      rw [hc0, mul_zero]
      exact (marriagePayoff_pos hW hy hlow).le⟩
    have := (csInf_le hbdd this).trans_lt p.women.signal_lt
    linarith
  · -- above the threshold the marriage payoff is at least `βc`
    obtain ⟨θ', hθ'A, hθ'θ⟩ := exists_lt_of_csInf_lt hA (lt_of_le_of_ne hle (Ne.symm hne))
    exact hθ'A.2.trans (marriagePayoff_strictMonoOn hW hy hθ'A.1 hθ hθ'θ).le

end Threshold

/-! ### The law of the meetings -/

section Draws

-- The signal's law is a probability measure.
private theorem signalMeasure_univ (P : Population) : P.signalMeasure univ = 1 := by
  rw [Population.signalMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_marginal P)
      (ae_restrict_of_forall_mem measurableSet_Icc fun θ hθ => marginal_nonneg P hθ),
    Population.integral_marginal, ENNReal.ofReal_one]

private instance (P : Population) : IsProbabilityMeasure P.signalMeasure :=
  ⟨signalMeasure_univ P⟩

-- Integrals against the signal's law are integrals against the marginal density.
private theorem integral_signalMeasure (P : Population) (φ : ℝ → ℝ) :
    ∫ θ, φ θ ∂P.signalMeasure = ∫ θ in P.signals, φ θ * P.marginal θ := by
  obtain ⟨g₀, hg₀, e₀⟩ := exists_measurable_integral P (w := fun _ => 1) measurable_const
  have hm : ∀ θ ∈ P.signals, P.marginal θ = g₀ θ := fun θ hθ => by
    rw [← e₀ θ hθ, Population.marginal]
    simp only [one_mul]
  have hmeas : AEMeasurable (fun θ => ENNReal.ofReal (P.marginal θ))
      (volume.restrict P.signals) :=
    (hg₀.ennreal_ofReal.aemeasurable).congr
      ((ae_restrict_iff' (measurableSet_Icc : MeasurableSet P.signals)).2
        (ae_of_all _ fun θ hθ => by
          change ENNReal.ofReal (g₀ θ) = ENNReal.ofReal (P.marginal θ)
          rw [hm θ hθ]))
  rw [Population.signalMeasure, integral_withDensity_eq_integral_toReal_smul₀ hmeas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Icc fun θ hθ => ?_
  rw [ENNReal.toReal_ofReal (marginal_nonneg P hθ), smul_eq_mul, mul_comm]

-- Almost every signal lies in the signals.
private theorem ae_signalMeasure_mem (P : Population) : ∀ᵐ θ ∂P.signalMeasure, θ ∈ P.signals :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Icc)

-- No signal has positive probability.
private theorem signalMeasure_singleton (P : Population) (θ₀ : ℝ) :
    P.signalMeasure {θ₀} = 0 := by
  refine withDensity_absolutelyContinuous _ _ ?_
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (measure_singleton θ₀).le) zero_le

-- One meeting: the signal about the woman met, and an independent uniform draw.
private def draw (p : Market) : Measure (ℝ × ℝ) :=
  p.women.signalMeasure.prod (volume.restrict (Icc (0 : ℝ) 1))

private instance (p : Market) : IsProbabilityMeasure (draw p) := by
  unfold draw
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  infer_instance

private theorem integral_draw (p : Market) {φ : ℝ → ℝ} (hφ : Measurable φ)
    (hb : ∃ C, ∀ θ, |φ θ| ≤ C) :
    ∫ z, φ z.1 ∂draw p = ∫ θ in p.women.signals, φ θ * p.women.marginal θ := by
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  obtain ⟨C, hC⟩ := hb
  have hint : Integrable φ p.women.signalMeasure :=
    Integrable.of_bound hφ.aestronglyMeasurable C (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs]; exact hC θ)
  rw [draw, integral_prod _ (hint.comp_fst _)]
  simp only [integral_const, probReal_univ, one_smul]
  exact integral_signalMeasure p.women φ

private theorem ae_draw_mem (p : Market) : ∀ᵐ z ∂draw p, z.1 ∈ p.women.signals :=
  QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst)
    (ae_signalMeasure_mem p.women)

private theorem ae_draw_ne (p : Market) (θ₀ : ℝ) : ∀ᵐ z ∂draw p, z.1 ≠ θ₀ := by
  have h : ∀ᵐ θ ∂p.women.signalMeasure, θ ≠ θ₀ := by
    rw [ae_iff]
    simpa using signalMeasure_singleton p.women θ₀
  exact QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst) h

end Draws


/-! ### Histories -/

section Histories

-- The law of `n` meetings.
private def histLaw (p : Market) (n : ℕ) : Measure (Fin n → ℝ × ℝ) :=
  Measure.pi fun _ => draw p

private instance (p : Market) (n : ℕ) : IsProbabilityMeasure (histLaw p n) := by
  unfold histLaw
  infer_instance

private theorem historyMeasure_eq (p : Market) (t : ℕ) :
    historyMeasure p.women t = histLaw p (t + 1) := rfl

-- Integrating over `n + 1` meetings: over the last one and over the first `n`.
private theorem integral_histLaw_succ (p : Market) (n : ℕ) (F : (Fin (n + 1) → ℝ × ℝ) → ℝ) :
    ∫ h, F h ∂histLaw p (n + 1) =
      ∫ q, F (Fin.snoc q.2 q.1) ∂((draw p).prod (histLaw p n)) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ × ℝ) (Fin.last n)
  have hmp : MeasurePreserving e (histLaw p (n + 1)) ((draw p).prod (histLaw p n)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => draw p) (Fin.last n)
  rw [← hmp.integral_comp' (fun q => F (Fin.snoc q.2 q.1))]
  congr 1
  funext h
  congr 1
  have := e.symm_apply_apply h
  simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_last'] at this
  exact this.symm

-- Almost surely every meeting's signal lies in the signals.
private theorem ae_histLaw_mem (p : Market) (n : ℕ) :
    ∀ᵐ g ∂histLaw p n, ∀ i, (g i).1 ∈ p.women.signals :=
  ae_all_iff.2 fun i =>
    (measurePreserving_eval (fun _ : Fin n => draw p) i).quasiMeasurePreserving.ae
    (ae_draw_mem p)

variable {p : Market} {W : StationaryProfile} {y : ℝ}

-- The probability that the man is still unmarried after the meetings `g`, under the policy `π`.
private def stay (π : Policy) (t : ℕ) (g : Fin t → ℝ × ℝ) : ℝ :=
  ∏ i : Fin t, if π ((List.ofFn g).take (i.val + 1)) then 1 - accM p W y (g i).1 else 1

private theorem ofFn_snoc {t : ℕ} (g : Fin t → ℝ × ℝ) (z : ℝ × ℝ) :
    List.ofFn (Fin.snoc g z : Fin (t + 1) → ℝ × ℝ) = List.ofFn g ++ [z] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem take_ofFn_snoc {t : ℕ} (g : Fin t → ℝ × ℝ) (z : ℝ × ℝ) {m : ℕ} (hm : m ≤ t) :
    (List.ofFn (Fin.snoc g z : Fin (t + 1) → ℝ × ℝ)).take m = (List.ofFn g).take m := by
  rw [ofFn_snoc, List.take_append_of_le_length (by simpa using hm)]

private theorem stay_snoc (π : Policy) {t : ℕ} (g : Fin t → ℝ × ℝ) (z : ℝ × ℝ) :
    stay (p := p) (W := W) (y := y) π (t + 1) (Fin.snoc g z) =
      stay (p := p) (W := W) (y := y) π t g *
        (if π (List.ofFn (Fin.snoc g z : Fin (t + 1) → ℝ × ℝ)) then 1 - accM p W y z.1 else 1) := by
  unfold stay
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine Finset.prod_congr rfl fun i _ => ?_
    rw [Fin.val_castSucc, take_ofFn_snoc g z (by omega), Fin.snoc_castSucc]
  · rw [Fin.val_last, List.take_of_length_le (by simp), Fin.snoc_last]

private theorem stay_mem (hy : y ∈ p.men.types) (π : Policy) {t : ℕ} (g : Fin t → ℝ × ℝ) :
    stay (p := p) (W := W) (y := y) π t g ∈ Icc (0 : ℝ) 1 := by
  have hf : ∀ i : Fin t, (if π ((List.ofFn g).take (i.val + 1)) then 1 - accM p W y (g i).1
      else 1) ∈ Icc (0 : ℝ) 1 := fun i => by
    have := accM_mem (W := W) hy (g i).1
    split_ifs
    · exact ⟨by linarith [this.2], by linarith [this.1]⟩
    · exact ⟨zero_le_one, le_rfl⟩
  exact ⟨Finset.prod_nonneg fun i _ => (hf i).1, Finset.prod_le_one₀ (fun i _ => (hf i).1)
    fun i _ => (hf i).2⟩

private theorem stay_zero (π : Policy) (g : Fin 0 → ℝ × ℝ) :
    stay (p := p) (W := W) (y := y) π 0 g = 1 := by
  simp [stay]

private theorem measurableSet_policy {π : Policy} (hπ : Admissible π) (t : ℕ) :
    MeasurableSet {h : Fin (t + 1) → ℝ × ℝ | π (List.ofFn h) = true} :=
  hπ t (measurableSet_singleton true)

private theorem measurable_stay (hy : y ∈ p.men.types) {π : Policy} (hπ : Admissible π) (t : ℕ) :
    Measurable (stay (p := p) (W := W) (y := y) π t) := by
  unfold stay
  refine Finset.measurable_prod _ fun i _ => ?_
  have hset : MeasurableSet {g : Fin t → ℝ × ℝ | π ((List.ofFn g).take (i.val + 1)) = true} := by
    have hproj : Measurable fun g : Fin t → ℝ × ℝ => Fin.take (i.val + 1) (by omega) g :=
      measurable_pi_iff.2 fun j => measurable_pi_apply _
    have := hproj (measurableSet_policy hπ i.val)
    convert this using 1
    ext g
    simp only [mem_preimage, Set.mem_ofPred_eq, Fin.ofFn_take_eq_take_ofFn]
  exact Measurable.ite hset (measurable_const.sub ((measurable_accM hy).comp
    ((measurable_pi_apply i).fst))) measurable_const

private theorem measurable_snoc (t : ℕ) :
    Measurable fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ) := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) => ℝ × ℝ) (Fin.last t)
  have : (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) =
      e.symm := by
    funext q
    simp only [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
      Fin.insertNth_last']
  rw [this]
  exact e.symm.measurable

private theorem measurableSet_policy_snoc {π : Policy} (hπ : Admissible π) (t : ℕ) :
    MeasurableSet {q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) |
      π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) = true} :=
  measurable_snoc t (measurableSet_policy hπ t)

-- The survival probability `J t` after `t` meetings.
private def J (π : Policy) (t : ℕ) : ℝ :=
  ∫ g, stay (p := p) (W := W) (y := y) π t g ∂histLaw p t

private theorem J_zero (π : Policy) : J (p := p) (W := W) (y := y) π 0 = 1 := by
  simp [J, stay_zero]

private theorem J_mem (hy : y ∈ p.men.types) (π : Policy) (t : ℕ) :
    J (p := p) (W := W) (y := y) π t ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun g => (stay_mem hy π g).1, ?_⟩
  calc J (p := p) (W := W) (y := y) π t ≤ ∫ _ : Fin t → ℝ × ℝ, (1 : ℝ) ∂histLaw p t := by
        refine integral_mono_of_nonneg (ae_of_all _ fun g => (stay_mem hy π g).1)
          (integrable_const _) (ae_of_all _ fun g => (stay_mem hy π g).2)
    _ = 1 := by simp

-- A bounded measurable function is integrable for a probability measure.
private theorem integrable_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {F : α → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ x, |F x| ≤ C) :
    Integrable F μ :=
  Integrable.of_bound hF.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

-- The expected payoff of period `t`, through the history of the first `t` meetings and the last
-- meeting.
private theorem periodPayoff_eq (π : Policy) (t : ℕ) :
    periodPayoff p.women p.men p.discount W y π t = p.discount ^ t *
      ∫ q, stay (p := p) (W := W) (y := y) π t q.2 *
        (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then payM p W y q.1.1 else 0)
        ∂((draw p).prod (histLaw p t)) := by
  rw [periodPayoff, historyMeasure_eq, integral_histLaw_succ]
  congr 1
  refine integral_congr_ae ?_
  have h1 : ∀ᵐ q ∂((draw p).prod (histLaw p t)), q.1.1 ∈ p.women.signals :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_draw_mem p)
  have h2 : ∀ᵐ q ∂((draw p).prod (histLaw p t)), ∀ i, (q.2 i).1 ∈ p.women.signals :=
    QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd (ae_histLaw_mem p t)
  filter_upwards [h1, h2] with q hq1 hq2
  simp only [Fin.snoc_last]
  congr 1
  · unfold survival stay
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [take_ofFn_snoc q.2 q.1 (by omega), Fin.snoc_castSucc, accM_of_mem (hq2 i)]
  · rw [payM_of_mem hq1]

-- The survival probability after one more meeting.
private theorem J_succ (π : Policy) (t : ℕ) :
    J (p := p) (W := W) (y := y) π (t + 1) =
      ∫ q, stay (p := p) (W := W) (y := y) π t q.2 *
        (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then 1 - accM p W y q.1.1
          else 1) ∂((draw p).prod (histLaw p t)) := by
  rw [J, integral_histLaw_succ]
  simp only [stay_snoc]

private theorem J_eq_prod (π : Policy) (t : ℕ) (φ : ℝ → ℝ) :
    ∫ q, stay (p := p) (W := W) (y := y) π t q.2 * φ q.1.1
      ∂((draw p).prod (histLaw p t)) = J (p := p) (W := W) (y := y) π t * ∫ z, φ z.1 ∂draw p := by
  rw [J, mul_comm, ← integral_prod_mul (μ := draw p) (ν := histLaw p t) (fun z => φ z.1)
    (stay (p := p) (W := W) (y := y) π t)]
  congr 1
  funext q
  ring

end Histories


/-! ### Verification -/

section Verification

variable {p : Market} {W : StationaryProfile} {y : ℝ}

private theorem payM_nonneg (hy : y ∈ p.men.types) (θ : ℝ) : 0 ≤ payM p W y θ :=
  (payM_mem (W := W) hy θ).1

private theorem measurable_dec {π : Policy} (hπ : Admissible π) (t : ℕ) {u v : ℝ × ℝ → ℝ}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) =>
      if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then u q.1 else v q.1 :=
  Measurable.ite (measurableSet_policy_snoc hπ t) (hu.comp measurable_fst)
    (hv.comp measurable_fst)

private theorem periodPayoff_nonneg (hy : y ∈ p.men.types) (π : Policy) (t : ℕ) :
    0 ≤ periodPayoff p.women p.men p.discount W y π t := by
  rw [periodPayoff_eq]
  refine mul_nonneg (pow_nonneg p.discount_pos.le t) (integral_nonneg fun q => ?_)
  refine mul_nonneg (stay_mem hy π q.2).1 ?_
  split_ifs
  · exact payM_nonneg hy _
  · exact le_rfl

-- The expected value of `β c + gain(c, θ)` over one meeting.
private theorem integral_draw_add (hy : y ∈ p.men.types) {c : ℝ} (hc0 : 0 ≤ c) :
    ∫ z, (p.discount * c + gain (p := p) (W := W) (y := y) c z.1) ∂draw p =
      p.discount * c + expectedGain (p := p) (W := W) (y := y) c := by
  rw [integral_draw p (φ := fun θ => p.discount * c + gain (p := p) (W := W) (y := y) c θ)
    (measurable_const.add (measurable_gain hy c)) ⟨p.discount * c + payBound p, fun θ => by
      have h5 := gain_nonneg (p := p) (W := W) (y := y) c θ
      have h4 := gain_le (W := W) hy hc0 θ
      rw [abs_of_nonneg (by have := p.discount_pos; positivity)]
      linarith⟩]
  have e : ∫ θ in p.women.signals, (p.discount * c + gain (p := p) (W := W) (y := y) c θ) *
      p.women.marginal θ = ∫ θ in p.women.signals, (p.discount * c * p.women.marginal θ +
        gain (p := p) (W := W) (y := y) c θ * p.women.marginal θ) :=
    setIntegral_congr_fun measurableSet_Icc fun θ _ => by ring
  rw [e, integral_add ((integrableOn_marginal p.women).const_mul _) (integrable_gain_mul hy c),
    integral_const_mul, Population.integral_marginal, mul_one]
  rfl

-- One period: the period's payoff plus the discounted value of continuing is at most the value
-- now, for the continuation value `c` that solves `(1 - β) c = G(c)`.
private theorem step_le (hy : y ∈ p.men.types) {π : Policy} (hπ : Admissible π) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c)
    (t : ℕ) :
    periodPayoff p.women p.men p.discount W y π t +
        p.discount ^ (t + 1) * c * J (p := p) (W := W) (y := y) π (t + 1) ≤
      p.discount ^ t * c * J (p := p) (W := W) (y := y) π t := by
  set β := p.discount
  have hβ := p.discount_pos
  set μ := (draw p).prod (histLaw p t)
  have hS : Measurable fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) =>
      stay (p := p) (W := W) (y := y) π t q.2 :=
    (measurable_stay (W := W) hy hπ t).comp measurable_snd
  have hA : Integrable (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => stay (p := p) (W := W) (y := y)
      π t q.2 * (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
        payM p W y q.1.1 else 0)) μ :=
    integrable_of_bound (hS.mul (measurable_dec hπ t ((measurable_payM hy).comp measurable_fst)
      measurable_const)) (C := payBound p) fun q => by
      have h1 := stay_mem (W := W) hy π q.2
      have h2 := payM_mem (W := W) hy q.1.1
      have h3 := accM_mem (W := W) hy q.1.1
      have : payBound p * accM p W y q.1.1 ≤ payBound p :=
        mul_le_of_le_one_right (payBound_pos p).le h3.2
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, (payBound_pos p).le]
  have hB : Integrable (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => stay (p := p) (W := W) (y := y)
      π t q.2 * (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
        1 - accM p W y q.1.1 else 1)) μ :=
    integrable_of_bound (hS.mul (measurable_dec hπ t (measurable_const.sub
      ((measurable_accM hy).comp measurable_fst)) measurable_const)) (C := 1) fun q => by
      have h1 := stay_mem (W := W) hy π q.2
      have h3 := accM_mem (W := W) hy q.1.1
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  have hC : Integrable (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => stay (p := p) (W := W) (y := y)
      π t q.2 * (β * c + gain (p := p) (W := W) (y := y) c q.1.1)) μ :=
    integrable_of_bound (hS.mul (measurable_const.add ((measurable_gain hy c).comp
      (measurable_fst.comp measurable_fst)))) (C := β * c + payBound p) fun q => by
      have h1 := stay_mem (W := W) hy π q.2
      have h4 := gain_le (W := W) hy hc0 q.1.1
      have h5 := gain_nonneg (p := p) (W := W) (y := y) c q.1.1
      have h6 : 0 ≤ β * c + gain (p := p) (W := W) (y := y) c q.1.1 := by
        have := mul_nonneg hβ.le hc0
        linarith
      rw [abs_of_nonneg (mul_nonneg h1.1 h6)]
      calc stay (p := p) (W := W) (y := y) π t q.2 *
            (β * c + gain (p := p) (W := W) (y := y) c q.1.1)
          ≤ 1 * (β * c + gain (p := p) (W := W) (y := y) c q.1.1) :=
            mul_le_mul_of_nonneg_right h1.2 h6
        _ ≤ β * c + payBound p := by linarith
  have hpoint : ∀ q : (ℝ × ℝ) × (Fin t → ℝ × ℝ),
      stay (p := p) (W := W) (y := y) π t q.2 *
          (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then payM p W y q.1.1
            else 0) +
        β * c * (stay (p := p) (W := W) (y := y) π t q.2 *
          (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then 1 - accM p W y q.1.1
            else 1)) ≤
      stay (p := p) (W := W) (y := y) π t q.2 *
        (β * c + gain (p := p) (W := W) (y := y) c q.1.1) := fun q => by
    have h1 := (stay_mem (W := W) hy π q.2).1
    have hg1 : payM p W y q.1.1 - β * c * accM p W y q.1.1 ≤
        gain (p := p) (W := W) (y := y) c q.1.1 := le_max_left _ _
    have hg2 := gain_nonneg (p := p) (W := W) (y := y) c q.1.1
    split_ifs <;> nlinarith
  have hint := integral_mono (μ := μ) (f := fun q => stay (p := p) (W := W) (y := y) π t q.2 *
      (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then payM p W y q.1.1 else 0) +
      β * c * (stay (p := p) (W := W) (y := y) π t q.2 *
        (if π (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then 1 - accM p W y q.1.1
          else 1)))
    (hA.add (hB.const_mul (β * c))) hC hpoint
  rw [integral_add hA (hB.const_mul _), integral_const_mul] at hint
  have hCeq : ∫ q, stay (p := p) (W := W) (y := y) π t q.2 *
      (β * c + gain (p := p) (W := W) (y := y) c q.1.1) ∂μ =
      J (p := p) (W := W) (y := y) π t * (β * c + expectedGain (p := p) (W := W) (y := y) c) := by
    rw [J_eq_prod π t (fun θ => β * c + gain (p := p) (W := W) (y := y) c θ),
      integral_draw_add hy hc0]
  rw [hCeq] at hint
  rw [periodPayoff_eq, J_succ]
  have hJ := (J_mem (W := W) hy π t).1
  have : p.discount ^ (t + 1) = p.discount ^ t * β := pow_succ _ _
  rw [this]
  have hbt : 0 ≤ p.discount ^ t := pow_nonneg hβ.le t
  rw [← hc] at hint
  have key := mul_le_mul_of_nonneg_left hint hbt
  nlinarith [key]

-- The stationary policy decides on the current signal.
private theorem stationaryPolicy_snoc (H : StationaryProfile) {t : ℕ} (g : Fin t → ℝ × ℝ)
    (z : ℝ × ℝ) :
    stationaryPolicy H y (List.ofFn (Fin.snoc g z : Fin (t + 1) → ℝ × ℝ)) = H.strategy y z.1 := by
  rw [stationaryPolicy, ofFn_snoc, List.getLast?_concat, Option.getD_some]

private theorem admissible_stationaryPolicy (H : StationaryProfile) (y : ℝ) :
    Admissible (stationaryPolicy H y) := by
  intro t
  have : (fun h : Fin (t + 1) → ℝ × ℝ => stationaryPolicy H y (List.ofFn h)) =
      fun h => H.strategy y (h (Fin.last t)).1 := by
    funext h
    rw [← Fin.snoc_init_self h, stationaryPolicy_snoc, Fin.snoc_last]
  rw [this]
  exact H.measurable.comp (measurable_const.prodMk ((measurable_pi_apply _).fst))

-- For the reservation-signal policy, the step holds with equality.
private theorem step_eq (hy : y ∈ p.men.types) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c) {θhat : ℝ}
    {H : StationaryProfile} (hd : ∀ θ ∈ p.women.signals, θ ≠ θhat →
      (H.strategy y θ = true ↔ 0 ≤ payM p W y θ - p.discount * c * accM p W y θ))
    (t : ℕ) :
    periodPayoff p.women p.men p.discount W y (stationaryPolicy H y) t +
        p.discount ^ (t + 1) * c * J (p := p) (W := W) (y := y) (stationaryPolicy H y) (t + 1) =
      p.discount ^ t * c * J (p := p) (W := W) (y := y) (stationaryPolicy H y) t := by
  set β := p.discount
  have hπ := admissible_stationaryPolicy H y
  have hβ := p.discount_pos
  set μ := (draw p).prod (histLaw p t)
  have hS : Measurable fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) =>
      stay (p := p) (W := W) (y := y) (stationaryPolicy H y) t q.2 :=
    (measurable_stay (W := W) hy hπ t).comp measurable_snd
  rw [periodPayoff_eq, J_succ]
  -- the period's payoff and the continuation combine into the gain, almost surely
  have hpoint : ∀ᵐ q ∂μ,
      stay (p := p) (W := W) (y := y) (stationaryPolicy H y) t q.2 *
          (if (stationaryPolicy H y) (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
            payM p W y q.1.1
            else 0) +
        β * c * (stay (p := p) (W := W) (y := y) (stationaryPolicy H y) t q.2 *
          (if (stationaryPolicy H y) (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
            1 - accM p W y q.1.1
            else 1)) =
      stay (p := p) (W := W) (y := y) (stationaryPolicy H y) t q.2 *
        (β * c + gain (p := p) (W := W) (y := y) c q.1.1) := by
    have h1 : ∀ᵐ q ∂μ, q.1.1 ∈ p.women.signals :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_draw_mem p)
    have h2 : ∀ᵐ q ∂μ, q.1.1 ≠ θhat :=
      QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst (ae_draw_ne p θhat)
    filter_upwards [h1, h2] with q hq1 hq2
    rw [stationaryPolicy_snoc]
    have hiff := hd q.1.1 hq1 hq2
    by_cases hdd : H.strategy y q.1.1 = true
    · simp only [hdd, ↓reduceIte, gain]
      rw [max_eq_left (hiff.1 hdd)]
      ring
    · have hu : payM p W y q.1.1 - β * c * accM p W y q.1.1 < 0 :=
        lt_of_not_ge fun h => hdd (hiff.2 h)
      simp only [hdd, Bool.false_eq_true, ↓reduceIte, gain]
      rw [max_eq_right hu.le]
      ring
  have hA : Integrable (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => stay (p := p) (W := W) (y := y)
      (stationaryPolicy H y) t q.2 *
        (if (stationaryPolicy H y) (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
        payM p W y q.1.1 else 0)) μ :=
    integrable_of_bound (hS.mul (measurable_dec hπ t ((measurable_payM hy).comp measurable_fst)
      measurable_const)) (C := payBound p) fun q => by
      have h1 := stay_mem (W := W) hy (stationaryPolicy H y) q.2
      have h2 := payM_mem (W := W) hy q.1.1
      have h3 := accM_mem (W := W) hy q.1.1
      have : payBound p * accM p W y q.1.1 ≤ payBound p :=
        mul_le_of_le_one_right (payBound_pos p).le h3.2
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, (payBound_pos p).le]
  have hB : Integrable (fun q : (ℝ × ℝ) × (Fin t → ℝ × ℝ) => stay (p := p) (W := W) (y := y)
      (stationaryPolicy H y) t q.2 *
        (if (stationaryPolicy H y) (List.ofFn (Fin.snoc q.2 q.1 : Fin (t + 1) → ℝ × ℝ)) then
        1 - accM p W y q.1.1 else 1)) μ :=
    integrable_of_bound (hS.mul (measurable_dec hπ t (measurable_const.sub
      ((measurable_accM hy).comp measurable_fst)) measurable_const)) (C := 1) fun q => by
      have h1 := stay_mem (W := W) hy (stationaryPolicy H y) q.2
      have h3 := accM_mem (W := W) hy q.1.1
      rw [abs_le]
      split_ifs <;> constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  have hsum := integral_congr_ae hpoint
  rw [integral_add hA (hB.const_mul _), integral_const_mul] at hsum
  rw [J_eq_prod (stationaryPolicy H y) t
    (fun θ => β * c + gain (p := p) (W := W) (y := y) c θ), integral_draw_add hy hc0] at hsum
  have : p.discount ^ (t + 1) = p.discount ^ t * β := pow_succ _ _
  rw [this]
  linear_combination p.discount ^ t * hsum -
    p.discount ^ t * J (p := p) (W := W) (y := y) (stationaryPolicy H y) t * hc

-- The partial sums of every admissible policy's discounted payoffs, with the continuation value
-- of the meetings still to come, are at most the continuation value.
private theorem sum_periodPayoff_le (hy : y ∈ p.men.types) {π : Policy} (hπ : Admissible π)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c) (T : ℕ) :
    ∑ t ∈ Finset.range T, periodPayoff p.women p.men p.discount W y π t ≤ c := by
  have hsum : ∀ T : ℕ, ∑ t ∈ Finset.range T, periodPayoff p.women p.men p.discount W y π t +
      p.discount ^ T * c * J (p := p) (W := W) (y := y) π T ≤ c := by
    intro T
    induction T with
    | zero => simp [J_zero]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have := step_le (W := W) hy hπ hc0 hc T
      linarith
  have := hsum T
  have : 0 ≤ p.discount ^ T * c * J (p := p) (W := W) (y := y) π T :=
    mul_nonneg (mul_nonneg (pow_nonneg p.discount_pos.le T) hc0) (J_mem hy π T).1
  linarith

-- Every admissible policy earns at most the continuation value.
private theorem expectedUtility_le (hy : y ∈ p.men.types) {π : Policy} (hπ : Admissible π)
    {c : ℝ} (hc0 : 0 ≤ c)
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c) :
    expectedUtility p.women p.men p.discount W y π ≤ c :=
  Real.tsum_le_of_sum_range_le (periodPayoff_nonneg hy π) (sum_periodPayoff_le hy hπ hc0 hc)

-- Every admissible policy's discounted payoffs are summable.
private theorem summable_periodPayoff (hy : y ∈ p.men.types) {π : Policy} (hπ : Admissible π) :
    Summable (periodPayoff p.women p.men p.discount W y π) := by
  obtain ⟨c, hc0, hc⟩ := exists_root (W := W) hy
  exact summable_of_sum_range_le (c := c) (periodPayoff_nonneg hy π)
    (sum_periodPayoff_le hy hπ hc0 hc)

-- A stationary policy that accepts exactly where the gain is attained, but perhaps at one signal,
-- earns the continuation value.
private theorem le_expectedUtility_of_sign (hy : y ∈ p.men.types) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c) {θhat : ℝ}
    {H : StationaryProfile} (hd : ∀ θ ∈ p.women.signals, θ ≠ θhat →
      (H.strategy y θ = true ↔ 0 ≤ payM p W y θ - p.discount * c * accM p W y θ)) :
    c ≤ expectedUtility p.women p.men p.discount W y (stationaryPolicy H y) := by
  set π := stationaryPolicy H y
  have hsum : ∀ T : ℕ, ∑ t ∈ Finset.range T, periodPayoff p.women p.men p.discount W y π t +
      p.discount ^ T * c * J (p := p) (W := W) (y := y) π T = c := by
    intro T
    induction T with
    | zero => simp [J_zero]
    | succ T ih =>
      rw [Finset.sum_range_succ]
      have := step_eq hy hc0 hc hd T
      linarith
  have hsummable : Summable (periodPayoff p.women p.men p.discount W y π) :=
    summable_of_sum_range_le (c := c) (periodPayoff_nonneg hy π) fun T => by
      have := hsum T
      have : 0 ≤ p.discount ^ T * c * J (p := p) (W := W) (y := y) π T :=
        mul_nonneg (mul_nonneg (pow_nonneg p.discount_pos.le T) hc0) (J_mem hy π T).1
      linarith
  have hlim := hsummable.hasSum.tendsto_sum_nat
  rw [expectedUtility]
  have hpow : Filter.Tendsto (fun T : ℕ => c - p.discount ^ T * c) Filter.atTop (nhds c) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one p.discount_pos.le p.discount_lt_one).mul_const c
    simpa using tendsto_const_nhds.sub this
  refine le_of_tendsto_of_tendsto' hpow hlim fun T => ?_
  have := hsum T
  have hJ := J_mem (W := W) hy π T
  have : p.discount ^ T * c * J (p := p) (W := W) (y := y) π T ≤ p.discount ^ T * c :=
    mul_le_of_le_one_right (mul_nonneg (pow_nonneg p.discount_pos.le T) hc0) hJ.2
  linarith

-- The reservation-signal policy earns the continuation value.
private theorem le_expectedUtility (hW : AcceptsSome p W) (hy : y ∈ p.men.types) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : (1 - p.discount) * c = expectedGain (p := p) (W := W) (y := y) c)
    {θhat : ℝ} (hθhat : ∀ θ ∈ p.women.signals, θ ≠ θhat →
      (θhat ≤ θ ↔ p.discount * c ≤ marriagePayoff p.women p.men p.discount W θ y))
    {H : StationaryProfile} (hH : ∀ θ ∈ p.women.signals, H.strategy y θ = true ↔ θhat ≤ θ) :
    c ≤ expectedUtility p.women p.men p.discount W y (stationaryPolicy H y) := by
  refine le_expectedUtility_of_sign hy hc0 hc (θhat := θhat) fun θ hθ hne => ?_
  have ha := acceptanceProbability_pos hW hy hθ
  have hmul := mul_marriagePayoff p.women p.men W p.discount_lt_one hθ hy
  rw [hH θ hθ, hθhat θ hθ hne, payM_of_mem hθ, accM_of_mem hθ, ← hmul]
  constructor
  · intro h
    nlinarith [mul_nonneg ha.le (sub_nonneg.2 h)]
  · intro h
    by_contra hlt
    nlinarith [mul_pos ha (sub_pos.2 (lt_of_not_ge hlt))]

end Verification


/-- **Optimal acceptance follows a reservation signal.** In the marriage market with noisy
signals, let the women follow a stationary strategy profile `W`. For a man of type $y$ who
observes the signal $\theta$ about the woman he meets, let $a(\theta, y)$ be the probability that
she accepts him, $\gamma(\theta, y)$ his expected payoff of marriage given that she accepts (zero
when $a(\theta, y) = 0$), $m(\theta)$ the marginal density of the signal and $\beta$ the discount
factor. Then:

1. there is a unique nonnegative bounded function $v$ on $[\underline\theta, \bar\theta] \times
   [\underline y, \bar y]$ that satisfies the man's functional equation
   $$v(\theta, y) = \max\{a(\theta, y)\, \gamma(\theta, y) + (1 - a(\theta, y))\, \beta\,
   E[v(\cdot, y)],\ \beta\, E[v(\cdot, y)]\}, \qquad E[v(\cdot, y)] =
   \int_{\underline\theta}^{\bar\theta} v(\theta, y)\, m(\theta)\, d\theta,$$
   with $\theta \mapsto v(\theta, y)\, m(\theta)$ integrable for each $y$;
2. if the set of types $x$ for which the woman's acceptance set $\Lambda_x$ has positive Lebesgue
   measure has positive measure, then for every type $y$ there is a threshold
   $\hat\theta(y) \in [\underline\theta, \bar\theta)$ such that the reservation-signal strategy,
   which accepts exactly the signals $\theta \ge \hat\theta(y)$, is an admissible policy whose
   expected discounted utility is at least that of every admissible policy. A policy maps the
   private history of signals and independent uniform draws to accepting or rejecting, and
   admissible means measurable in the history.

Source's version: Chade states this as Proposition 1, with nonempty $\Lambda_x$ in 2. He proves 1 by
Blackwell's sufficient conditions and the contraction mapping theorem on the nonnegative bounded
functions with the sup norm, and 2 from the functional equation: the marriage payoff $\gamma$ is
strictly increasing in $\theta$ by the strict monotone likelihood ratio property of the conditional
density of the partner's type given the signal and acceptance (citing P. Milgrom, "Good news and bad
news: representation theorems and applications", Bell J. Econ. 12 (1981), 380–391, Proposition 4
(not read)), continuous in $\theta$ by dominated convergence, and largest at $\bar\theta$. The
proofs are derived here.

Source: H. Chade, "Matching with noise and the acceptance curse", *Journal of Economic Theory*
129(1) (2006), 81–113 (the published version, the version read): Section 3.1, the functional
equation (1), Proposition 1 and its proof, and Lemma 1. -/
theorem reservationSignal_optimal (p : Market) (W : StationaryProfile) :
    (∃ v : ℝ → ℝ → ℝ,
      ((∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types, 0 ≤ v θ y) ∧
        (∃ C, ∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types, |v θ y| ≤ C) ∧
        ∀ y ∈ p.men.types,
          IntegrableOn (fun θ => v θ y * p.women.marginal θ) p.women.signals ∧
          ∀ θ ∈ p.women.signals, v θ y = max
            (acceptanceProbability p.women p.men W θ y *
                marriagePayoff p.women p.men p.discount W θ y +
              (1 - acceptanceProbability p.women p.men W θ y) * p.discount *
                ∫ s in p.women.signals, v s y * p.women.marginal s)
            (p.discount * ∫ s in p.women.signals, v s y * p.women.marginal s)) ∧
      ∀ v' : ℝ → ℝ → ℝ, (∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types, 0 ≤ v' θ y) →
        (∃ C, ∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types, |v' θ y| ≤ C) →
        (∀ y ∈ p.men.types,
          IntegrableOn (fun θ => v' θ y * p.women.marginal θ) p.women.signals ∧
          ∀ θ ∈ p.women.signals, v' θ y = max
            (acceptanceProbability p.women p.men W θ y *
                marriagePayoff p.women p.men p.discount W θ y +
              (1 - acceptanceProbability p.women p.men W θ y) * p.discount *
                ∫ s in p.women.signals, v' s y * p.women.marginal s)
            (p.discount * ∫ s in p.women.signals, v' s y * p.women.marginal s)) →
        ∀ θ ∈ p.women.signals, ∀ y ∈ p.men.types, v' θ y = v θ y) ∧
    (0 < volume {x ∈ p.women.types | 0 < volume (acceptanceSet p.men W x)} →
      ∀ y ∈ p.men.types, ∃ θhat ∈ Ico p.women.signalLower p.women.signalUpper,
        ∀ H : StationaryProfile, (∀ θ ∈ p.women.signals, H.strategy y θ = true ↔ θhat ≤ θ) →
          Admissible (stationaryPolicy H y) ∧
          ∀ π : Policy, Admissible π →
            expectedUtility p.women p.men p.discount W y π ≤
              expectedUtility p.women p.men p.discount W y (stationaryPolicy H y)) := by
  have hβ := p.discount_lt_one
  have hβ' := p.discount_pos
  refine ⟨?_, fun hW y hy => ?_⟩
  · -- item 1: the continuation value is the root, and the value follows from it
    classical
    set Ψ : ℝ → ℝ := fun y => if hy : y ∈ p.men.types then
      Classical.choose (exists_root (W := W) hy) else 0 with hΨdef
    have hΨ : ∀ y (hy : y ∈ p.men.types), 0 ≤ Ψ y ∧
        (1 - p.discount) * Ψ y = expectedGain (p := p) (W := W) (y := y) (Ψ y) := fun y hy => by
      simp only [hΨdef, hy, ↓reduceDIte]
      exact Classical.choose_spec (exists_root (W := W) hy)
    set v : ℝ → ℝ → ℝ := fun θ y => max (acceptanceProbability p.women p.men W θ y *
        marriagePayoff p.women p.men p.discount W θ y +
      (1 - acceptanceProbability p.women p.men W θ y) * p.discount * Ψ y) (p.discount * Ψ y)
      with hvdef
    have hv : ∀ y ∈ p.men.types, ∀ θ ∈ p.women.signals,
        v θ y = p.discount * Ψ y + gain (p := p) (W := W) (y := y) (Ψ y) θ := fun y hy θ hθ =>
      max_eq_add_gain hy hθ (Ψ y)
    have hvint : ∀ y ∈ p.men.types,
        IntegrableOn (fun θ => v θ y * p.women.marginal θ) p.women.signals := fun y hy =>
      IntegrableOn.congr_fun (((integrableOn_marginal p.women).const_mul (p.discount * Ψ y)).add
        (integrable_gain_mul hy (Ψ y))) (fun θ hθ => by
          simp only [Pi.add_apply]
          rw [hv y hy θ hθ]
          ring) measurableSet_Icc
    have hE : ∀ y ∈ p.men.types, ∫ s in p.women.signals, v s y * p.women.marginal s = Ψ y :=
      fun y hy => by
        have e : ∫ s in p.women.signals, v s y * p.women.marginal s =
            ∫ s in p.women.signals, (p.discount * Ψ y * p.women.marginal s +
              gain (p := p) (W := W) (y := y) (Ψ y) s * p.women.marginal s) :=
          setIntegral_congr_fun measurableSet_Icc fun s hs => by
            rw [hv y hy s hs]
            ring
        rw [e, integral_add ((integrableOn_marginal p.women).const_mul _)
          (integrable_gain_mul hy (Ψ y)), integral_const_mul, Population.integral_marginal]
        have := (hΨ y hy).2
        unfold expectedGain at this
        linarith
    refine ⟨v, ⟨fun θ hθ y hy => ?_, ?_, fun y hy => ⟨hvint y hy, fun θ hθ => ?_⟩⟩,
      fun v' _ _ hv' θ hθ y hy => ?_⟩
    · exact (mul_nonneg hβ'.le (hΨ y hy).1).trans (le_max_right _ _)
    · refine ⟨p.discount * (payBound p / (1 - p.discount)) + payBound p,
        fun θ hθ y hy => ?_⟩
      have h0 := (hΨ y hy).1
      have hG : expectedGain (p := p) (W := W) (y := y) (Ψ y) ≤ payBound p := by
        calc expectedGain (p := p) (W := W) (y := y) (Ψ y)
            ≤ ∫ s in p.women.signals, payBound p * p.women.marginal s :=
              setIntegral_mono_on (integrable_gain_mul hy (Ψ y))
                ((integrableOn_marginal p.women).const_mul _) measurableSet_Icc fun s hs =>
                  mul_le_mul_of_nonneg_right (gain_le hy h0 s) (marginal_nonneg p.women hs)
          _ = payBound p := by rw [integral_const_mul, Population.integral_marginal, mul_one]
      have hΨle : Ψ y ≤ payBound p / (1 - p.discount) := by
        rw [le_div_iff₀ (by linarith)]
        linarith [(hΨ y hy).2]
      rw [hv y hy θ hθ, abs_of_nonneg (add_nonneg (mul_nonneg hβ'.le h0) (gain_nonneg _ _))]
      have := gain_le (W := W) hy h0 θ
      nlinarith [mul_le_mul_of_nonneg_left hΨle hβ'.le]
    · rw [hE y hy]
    · have hroot := root_of_solution hy (hv' y hy).2
      have hroot' := (hΨ y hy).2
      have heq := root_unique hy hroot hroot'
      rw [(hv' y hy).2 θ hθ, heq]
  · -- item 2
    obtain ⟨c, hc0, hc⟩ := exists_root (W := W) hy
    obtain ⟨θhat, hmem, hθhat⟩ := exists_threshold hW hy hc
    exact ⟨θhat, hmem, fun H hH => ⟨admissible_stationaryPolicy H y, fun π hπ =>
      (expectedUtility_le hy hπ hc0 hc).trans (le_expectedUtility hW hy hc0 hc hθhat hH)⟩⟩


-- For every profile of the women, the men's optimal values: the solution of item 1 of
-- `reservationSignal_optimal`, with its continuation value, which the policy accepting exactly
-- where the gain is attained earns.
theorem nonempty_bellmanValues (p : Market) (W : StationaryProfile) :
    Nonempty (BellmanValues p.women p.men p.discount W) := by
  obtain ⟨v, ⟨hv0, -, hv⟩, -⟩ := (reservationSignal_optimal p W).1
  set Ψ : ℝ → ℝ := fun y => ∫ s in p.women.signals, v s y * p.women.marginal s with hΨdef
  have hroot : ∀ y ∈ p.men.types,
      (1 - p.discount) * Ψ y = expectedGain (p := p) (W := W) (y := y) (Ψ y) := fun y hy =>
    root_of_solution hy (hv y hy).2
  have hΨ0 : ∀ y ∈ p.men.types, 0 ≤ Ψ y := fun y hy =>
    setIntegral_nonneg measurableSet_Icc fun s hs =>
      mul_nonneg (hv0 s hs y hy) (marginal_nonneg p.women hs)
  have hopt : ∀ y ∈ p.men.types, ∃ π : Policy, Admissible π ∧
      expectedUtility p.women p.men p.discount W y π = Ψ y := fun y hy => by
    let H : StationaryProfile :=
      { strategy := fun _ θ => decide (0 ≤ payM p W y θ - p.discount * Ψ y * accM p W y θ)
        measurable := measurable_to_bool <| by
          have : (fun z : ℝ × ℝ =>
              decide (0 ≤ payM p W y z.2 - p.discount * Ψ y * accM p W y z.2)) ⁻¹' {true} =
              {z | 0 ≤ payM p W y z.2 - p.discount * Ψ y * accM p W y z.2} := by
            ext z
            simp
          rw [this]
          exact measurableSet_le measurable_const (((measurable_payM hy).sub
            (measurable_const.mul (measurable_accM hy))).comp measurable_snd) }
    refine ⟨stationaryPolicy H y, admissible_stationaryPolicy H y, le_antisymm
      (expectedUtility_le hy (admissible_stationaryPolicy H y) (hΨ0 y hy) (hroot y hy))
      (le_expectedUtility_of_sign hy (hΨ0 y hy) (hroot y hy) (θhat := 0) fun θ _ _ => ?_)⟩
    simp [H]
  exact ⟨{
    value := v
    continuation := Ψ
    value_integrable := fun y hy => (hv y hy).1
    utility_summable := fun y hy _ hπ => summable_periodPayoff hy hπ
    optimal_value := fun y hy => by
      obtain ⟨π₀, hπ₀, hEU⟩ := hopt y hy
      refine (IsGreatest.csSup_eq (s := {u : ℝ | ∃ π : Policy, Admissible π ∧
        u = expectedUtility p.women p.men p.discount W y π}) ⟨⟨π₀, hπ₀, hEU.symm⟩, ?_⟩).symm
      rintro u ⟨π, hπ, rfl⟩
      exact expectedUtility_le hy hπ (hΨ0 y hy) (hroot y hy)
    bellman := fun θ hθ y hy => (hv y hy).2 θ hθ
    continuation_eq := fun y _ => rfl }⟩

end

end Domains.Economics.MarriageMarketWithNoisySignals
