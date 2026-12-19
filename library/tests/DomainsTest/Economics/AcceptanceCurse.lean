/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.AcceptanceCurse
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The acceptance curse in a market with linear signal densities

A population with types in `[1, 2]`, a uniform type density and signal densities
`1 + (x - 3/2)(s - 1/2)` on `[0, 1]` satisfies every condition of the model, the strict monotone
likelihood ratio property included. With this population on both sides and discount `1/2`:

* the women accepting exactly the signals `s ≥ 1/2` form a reservation-signal profile with
  constant, hence nondecreasing, thresholds, so all three items of `acceptance_curse` apply;
* when the women accept only the top signal, no man is ever accepted, and `v = 0`, `Ψ = 0` solve
  the man's functional equation, so the hypotheses of item 3 can be met.
-/

@[expose] public section

namespace DomainsTest.Economics.AcceptanceCurse

open MeasureTheory Set Domains.Economics.MarriageMarketWithNoisySignals

noncomputable section

-- The signal density: `s` is the signal, `x` the type.
def lin (s x : ℝ) : ℝ := 1 + (x - 3 / 2) * (s - 1 / 2)

theorem integral_lin {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    ∫ r in Icc 0 s, lin r x = s + (x - 3 / 2) * (s ^ 2 / 2 - s / 2) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hs]
  have h1 : IntervalIntegrable (fun _ : ℝ => (1 : ℝ)) volume 0 s := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun r : ℝ => (x - 3 / 2) * (r - 1 / 2)) volume 0 s :=
    (by fun_prop : Continuous fun r : ℝ => (x - 3 / 2) * (r - 1 / 2)).intervalIntegrable _ _
  simp only [lin]
  rw [intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun r : ℝ => r) (g := fun _ => (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable 0 s) intervalIntegrable_const,
    integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem cumulativeDensity_lin {s : ℝ} (hs : 0 ≤ s) :
    cumulativeDensity 0 lin s = fun x => s + (x - 3 / 2) * (s ^ 2 / 2 - s / 2) := by
  funext x
  exact integral_lin hs x

-- The population, with every condition of the model checked.
def pop : Population where
  typeLower := 1
  typeUpper := 2
  signalLower := 0
  signalUpper := 1
  type_pos := one_pos
  type_lt := one_lt_two
  signal_lt := zero_lt_one
  density := fun _ => 1
  signalDensity := lin
  density_continuous := continuousOn_const
  density_pos := fun _ _ => one_pos
  density_integral := by norm_num
  signal_continuous := by
    unfold lin
    fun_prop
  signal_pos := fun s hs x hx => by
    unfold lin
    nlinarith [hs.1, hs.2, hx.1, hx.2, mul_nonneg (sub_nonneg.2 hs.1) (sub_nonneg.2 hx.1)]
  signal_integral := fun x _ => by
    rw [integral_lin zero_le_one]
    ring
  cdf_differentiable := fun s hs => by
    rw [cumulativeDensity_lin hs.1]
    fun_prop
  cdf_derivative_bounded := ⟨1, zero_le_one, fun s hs x hx => by
    rw [cumulativeDensity_lin hs.1]
    have hd : HasDerivWithinAt (fun x : ℝ => s + (x - 3 / 2) * (s ^ 2 / 2 - s / 2))
        (s ^ 2 / 2 - s / 2) (Icc 1 2) x := by
      have := ((hasDerivAt_id x).sub_const (3 / 2 : ℝ)).mul_const (s ^ 2 / 2 - s / 2)
      simpa using (this.const_add s).hasDerivWithinAt
    rw [hd.derivWithin (uniqueDiffOn_Icc one_lt_two x hx), abs_le]
    constructor <;> nlinarith [hs.1, hs.2]⟩
  strict_mlr := fun s _ s' _ x _ x' _ hs hx => by
    unfold lin
    nlinarith [mul_pos (sub_pos.2 hs) (sub_pos.2 hx)]

def market : Market where
  women := pop
  men := pop
  discount := 1 / 2
  discount_pos := by norm_num
  discount_lt_one := by norm_num

-- Every woman accepts exactly the signals `s ≥ c`.
def above (c : ℝ) : StationaryProfile where
  strategy := fun _ s => decide (c ≤ s)
  measurable := measurable_to_bool <| by
    have : (fun z : ℝ × ℝ => decide (c ≤ z.2)) ⁻¹' {true} = {z | c ≤ z.2} := by
      ext z
      simp
    rw [this]
    exact measurableSet_le measurable_const measurable_snd

theorem isReservationProfile_above {c : ℝ} (hc : c ∈ pop.signals) :
    IsReservationProfile market.women market.men (above c) fun _ => c :=
  fun _ _ => ⟨hc, fun _ _ => decide_eq_true_iff⟩

theorem half_mem : (1 / 2 : ℝ) ∈ pop.signals := ⟨by norm_num [pop], by norm_num [pop]⟩

theorem one_mem : (1 : ℝ) ∈ pop.signals := ⟨by norm_num [pop], by norm_num [pop]⟩

-- Items 1 and 2 for the threshold `1/2`.
example : ∀ θ ∈ pop.signals, MonotoneOn
    (fun y => acceptanceProbability pop pop (above (1 / 2)) θ y) pop.types :=
  (acceptance_curse market _ _ (isReservationProfile_above half_mem)).1

example : ∀ θ ∈ pop.signals,
    MonotoneOn (fun y => marriagePayoff pop pop (1 / 2) (above (1 / 2)) θ y) pop.types ∧
      ∀ y ∈ pop.types, marriagePayoff pop pop (1 / 2) (above (1 / 2)) θ y ≤
        ∫ x in pop.types, x / (1 - 1 / 2) * pop.posterior x θ :=
  (acceptance_curse market _ _ (isReservationProfile_above half_mem)).2.1 monotoneOn_const

-- The acceptance set of the threshold `1/2`.
theorem acceptanceSet_above_half (x : ℝ) :
    acceptanceSet pop (above (1 / 2)) x = Icc (1 / 2) 1 := by
  ext s
  simp only [acceptanceSet, above, decide_eq_true_eq, mem_Icc, Population.signals, pop]
  constructor
  · rintro ⟨⟨_, h1⟩, h⟩
    exact ⟨h, h1⟩
  · rintro ⟨h, h1⟩
    exact ⟨⟨by linarith, h1⟩, h⟩

theorem integral_lin_upper_half (y : ℝ) :
    ∫ r in Icc (1 / 2 : ℝ) 1, lin r y = 1 / 2 + (y - 3 / 2) / 8 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h2 : IntervalIntegrable (fun r : ℝ => (y - 3 / 2) * (r - 1 / 2)) volume (1 / 2) 1 :=
    (by fun_prop : Continuous fun r : ℝ => (y - 3 / 2) * (r - 1 / 2)).intervalIntegrable _ _
  simp only [lin]
  rw [intervalIntegral.integral_add intervalIntegrable_const h2,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun r : ℝ => r) (g := fun _ => (1 / 2 : ℝ))
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

-- Over the types, the signal density of every signal integrates to one, so the marginal density
-- of the signal is one and the posterior is the signal density itself.
theorem integral_lin_types (θ : ℝ) : ∫ x in Icc (1 : ℝ) 2, lin θ x = 1 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have h2 : IntervalIntegrable (fun x : ℝ => (x - 3 / 2) * (θ - 1 / 2)) volume 1 2 :=
    (by fun_prop : Continuous fun x : ℝ => (x - 3 / 2) * (θ - 1 / 2)).intervalIntegrable _ _
  simp only [lin]
  rw [intervalIntegral.integral_add intervalIntegrable_const h2,
    intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub (f := fun x : ℝ => x) (g := fun _ => (3 / 2 : ℝ))
      (continuous_id.intervalIntegrable _ _) intervalIntegrable_const, integral_id,
    intervalIntegral.integral_const, intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

theorem marginal_pop (θ : ℝ) : pop.marginal θ = 1 := by
  change ∫ x in Icc (1 : ℝ) 2, lin θ x * 1 = 1
  simp only [mul_one]
  exact integral_lin_types θ

-- In closed form, the acceptance probability for the threshold `1/2` is
-- `1/2 + (y - 3/2)/8`, whatever the signal.
theorem acceptanceProbability_above_half (θ y : ℝ) :
    acceptanceProbability pop pop (above (1 / 2)) θ y = 1 / 2 + (y - 3 / 2) / 8 := by
  have hP : ∀ x, partnerAcceptance pop (above (1 / 2)) x y = 1 / 2 + (y - 3 / 2) / 8 := fun x => by
    rw [partnerAcceptance, acceptanceSet_above_half]
    exact integral_lin_upper_half y
  have hpost : ∀ x, pop.posterior x θ = lin θ x := fun x => by
    rw [Population.posterior, marginal_pop]
    change lin θ x * 1 / 1 = lin θ x
    ring
  simp only [acceptanceProbability, hP, hpost]
  rw [integral_const_mul]
  change (1 / 2 + (y - 3 / 2) / 8) * ∫ x in Icc (1 : ℝ) 2, lin θ x = _
  rw [integral_lin_types, mul_one]

-- So the probability of being accepted rises from `7/16` for the lowest type to `9/16` for the
-- highest, as item 1 says it must not fall.
example : acceptanceProbability pop pop (above (1 / 2)) 0 1 = 7 / 16 ∧
    acceptanceProbability pop pop (above (1 / 2)) 0 2 = 9 / 16 := by
  constructor <;> rw [acceptanceProbability_above_half] <;> norm_num

example : acceptanceProbability pop pop (above (1 / 2)) 0 1 ≤
    acceptanceProbability pop pop (above (1 / 2)) 0 2 :=
  (acceptance_curse market _ _ (isReservationProfile_above half_mem)).1 0
    ⟨by norm_num [market, pop], by norm_num [market, pop]⟩
    ⟨by norm_num [market, pop], by norm_num [market, pop]⟩
    ⟨by norm_num [market, pop], by norm_num [market, pop]⟩ (by norm_num)

-- When the women accept only the top signal, no man is accepted.
theorem acceptanceProbability_above_one (θ y : ℝ) :
    acceptanceProbability pop pop (above 1) θ y = 0 := by
  have hnull : ∀ x, volume (acceptanceSet pop (above 1) x) = 0 := fun x => by
    refine measure_mono_null (t := {1}) (fun s hs => ?_) (measure_singleton 1)
    simp only [acceptanceSet, above, Set.mem_sep_iff, decide_eq_true_eq] at hs
    exact le_antisymm hs.1.2 hs.2
  have : ∀ x, partnerAcceptance pop (above 1) x y = 0 := fun x =>
    setIntegral_measure_zero _ (hnull x)
  simp [acceptanceProbability, this]

-- So `v = 0` and `Ψ = 0` solve the man's functional equation, and item 3 applies to them.
example : MonotoneOn (fun _ : ℝ => (0 : ℝ)) pop.types :=
  (acceptance_curse market _ _ (isReservationProfile_above (c := 1) one_mem)).2.2
    monotoneOn_const (fun _ _ => 0) (fun _ => 0) (fun _ _ => by simp)
    (fun θ _ y _ => by
      change (0 : ℝ) = max (acceptanceProbability pop pop (above 1) θ y * _ +
        (1 - acceptanceProbability pop pop (above 1) θ y) * (1 / 2) * 0) ((1 / 2) * 0)
      simp [acceptanceProbability_above_one])
    (fun _ _ => by simp)

end

end DomainsTest.Economics.AcceptanceCurse
