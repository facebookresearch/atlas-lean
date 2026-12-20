/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.EulerLotka
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Case and instantaneous reproduction numbers

Case reproduction is the forward average of instantaneous reproduction under
separable infectiousness and a normalized generation-time distribution.

## Main results

* `caseReproduction_eq_forwardAverage`: for a separable renewal kernel `β t τ = Φ t * w τ` with a
  normalized generation-time density `w`, the instantaneous reproduction number is `Φ`, it equals
  incidence divided by total infectivity, case reproduction is its forward `w`-weighted average,
  and under exponential growth both equal the Euler–Lotka reproduction number; the binned
  analogues hold for incidence reported in integer bins.

The proof observes that normalization of `w` makes the instantaneous reproduction number equal to
`Φ`, and that the renewal equation then reads `I t = Φ t * totalInfectivity I w t`.
-/

@[expose] public section

open MeasureTheory Set

namespace WantedExt.Biology.Epidemiology

/-- The instantaneous reproduction number at calendar time `t`, `R(t) = ∫_0^∞ β(t, τ) dτ`: the
infectiousness `β t τ` integrated over infection ages `τ ≥ 0`, taken as `0` when the integral does
not converge. Fraser (2007), equation (3), defines it for the nonnegative infectiousness of the
renewal model (1) as the average number of people someone infected at time `t` could expect to
infect should conditions remain unchanged. -/
noncomputable def instantaneousReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β t τ

/-- The case reproduction number of an individual infected at calendar time `t`,
`R_c(t) = ∫_0^∞ β(t + τ, τ) dτ`, taken as `0` when the integral does not converge. Fraser (2007),
equation (2), defines it for the nonnegative infectiousness of the renewal model (1) as the average
number of people someone infected at time `t` can expect to infect, the total infection hazard from
time `t` onwards. -/
noncomputable def caseReproduction (β : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), β (t + τ) τ

/-- The total infectivity at calendar time `t`, `∫_0^∞ I(t - τ) w(τ) dτ`: past incidence weighted by
`w`, taken as `0` when the integral does not converge. It is the denominator of the estimator (7) of
the instantaneous reproduction number in Fraser (2007), where `I` is the mean incidence and `w` the
generation time distribution, of total integral 1 (equations (5) and (6)). -/
noncomputable def totalInfectivity (I w : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ τ in Ici (0 : ℝ), I (t - τ) * w τ

/-- The measure on `[0, ∞)` with density `w`, negative values of `w` counting as `0`. Wallinga and
Lipsitch (2007, section 2(b)) take the generation-interval distribution `g(a)`, `a ≥ 0`, to be a
probability density. -/
noncomputable def generationIntervalMeasure (w : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ici (0 : ℝ))).withDensity (fun τ => ENNReal.ofReal (w τ))

/-- The instantaneous reproduction number for incidence reported in bins, `∑_{j ≥ 1} β(t, j)`: the
infectiousness summed over positive integer lags, taken as `0` when the sum does not converge. In
the binned setting of Fraser (2007), incidence is a time series of cases per bin and the generation
time distribution is discretised into masses `w_j` of total 1; equations (9) and (10) are the
resulting estimators of the two reproduction numbers. -/
noncomputable def binnedInstantaneousReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β t (j + 1)

/-- The case reproduction number for incidence reported in bins, `∑_{j ≥ 1} β(t + j, j)`: the
infectiousness of an individual infected in bin `t`, summed over positive integer lags and taken as
`0` when the sum does not converge. Fraser (2007), equations (9) and (10), gives the binned
estimators of the two reproduction numbers, with a discretised generation time distribution `w_j` of
total 1. -/
noncomputable def binnedCaseReproduction (β : ℤ → ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, β (t + (j + 1 : ℕ)) (j + 1)

/-- Past binned incidence weighted by the generation-time mass at each positive lag,
`∑_{j ≥ 1} I(t - j) w(j)`, taken as `0` when the sum does not converge. It is the denominator of the
binned estimators in Fraser (2007), equations (9) and (10), where the masses `w_j` of the
discretised generation time distribution sum to 1. -/
noncomputable def binnedTotalInfectivity (I : ℤ → ℝ) (w : ℕ → ℝ) (t : ℤ) : ℝ :=
  ∑' j : ℕ, I (t - (j + 1 : ℕ)) * w (j + 1)

set_option linter.unusedVariables false in
/-- **Case reproduction as a smoothed instantaneous reproduction number.**
In the renewal model without susceptible depletion, suppose the nonnegative
infectiousness kernel is separable as `β t τ = Φ t * w τ`, where `w` is a
nonnegative, integrable density of total mass one on `[0, ∞)`. Then infectiousness
is instantaneous reproduction times `w`; instantaneous reproduction is incidence
divided by total infectivity whenever the latter is positive; and case reproduction
is the forward moving average of instantaneous reproduction weighted by `w`.
For positive exponential incidence with a finite exponential moment, both numbers
are constant and equal to the reciprocal of that moment, equivalently the
Euler–Lotka `reproductionNumber` of the measure with density `w`.

The binned refinement assumes its own separable renewal kernel and a normalized mass function on
positive integer lags. It gives the incidence quotient when its denominator is positive, the forward
weighted sum, and the sum of weighted incidence quotients when all the future denominators involved
are positive. Calendar time is integer-valued, so subtraction does not truncate at zero.
Integrability of weighted past incidence and forward infectiousness, and their discrete summability
counterparts, explicitly express the finiteness needed for these reproduction numbers and averages.

Sources: C. Fraser, *Estimating individual and household reproduction numbers in
an emerging epidemic*, PLoS ONE (2007), Methods, equations (1)–(12) and (22)–(39),
https://doi.org/10.1371/journal.pone.0000758; J. Wallinga and M. Lipsitch,
*How generation intervals shape the relationship between growth rates and
reproductive numbers*, Proceedings of the Royal Society B (2007), equation (2.9),
https://doi.org/10.1098/rspb.2006.3754. -/
public theorem caseReproduction_eq_forwardAverage :
    (∀ (I Φ w : ℝ → ℝ) (β : ℝ → ℝ → ℝ)
      (hI : ∀ t, 0 ≤ I t)
      (hβ : ∀ t τ, 0 ≤ τ → 0 ≤ β t τ)
      (hw : ∀ τ, 0 ≤ τ → 0 ≤ w τ)
      (hw_integrable : IntegrableOn w (Ici (0 : ℝ)))
      (hw_mass : ∫ τ in Ici (0 : ℝ), w τ = 1)
      (hseparable : ∀ t τ, 0 ≤ τ → β t τ = Φ t * w τ)
      (hpast : ∀ t, IntegrableOn (fun τ => I (t - τ) * w τ) (Ici (0 : ℝ)))
      (hforward : ∀ t, IntegrableOn (fun τ => β (t + τ) τ) (Ici (0 : ℝ)))
      (hrenewal : ∀ t, I t = ∫ τ in Ici (0 : ℝ), β t τ * I (t - τ)),
      (∀ t τ, 0 ≤ τ → β t τ = instantaneousReproduction β t * w τ) ∧
      (∀ t, 0 < totalInfectivity I w t →
        instantaneousReproduction β t = I t / totalInfectivity I w t) ∧
      (∀ t, caseReproduction β t =
        ∫ τ in Ici (0 : ℝ), instantaneousReproduction β (t + τ) * w τ) ∧
      (∀ (r : ℝ) (hI0 : 0 < I 0)
        (hexponential : ∀ t, I t = I 0 * Real.exp (r * t))
        (hmoment : IntegrableOn (fun τ => Real.exp (-r * τ) * w τ) (Ici (0 : ℝ))),
        ∀ t,
          instantaneousReproduction β t = caseReproduction β t ∧
          caseReproduction β t =
            1 / (∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ) ∧
          caseReproduction β t =
            MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber
              (generationIntervalMeasure w) r)) ∧
    (∀ (I Φ : ℤ → ℝ) (w : ℕ → ℝ) (β : ℤ → ℕ → ℝ)
      (hI : ∀ t, 0 ≤ I t)
      (hβ : ∀ t j, 1 ≤ j → 0 ≤ β t j)
      (hw : ∀ j, 1 ≤ j → 0 ≤ w j)
      (hw_summable : Summable (fun j : ℕ => w (j + 1)))
      (hw_mass : ∑' j : ℕ, w (j + 1) = 1)
      (hseparable : ∀ t j, 1 ≤ j → β t j = Φ t * w j)
      (hpast : ∀ t, Summable (fun j : ℕ => I (t - (j + 1 : ℕ)) * w (j + 1)))
      (hforward : ∀ t, Summable (fun j : ℕ => β (t + (j + 1 : ℕ)) (j + 1)))
      (hrenewal : ∀ t, I t = ∑' j : ℕ, β t (j + 1) * I (t - (j + 1 : ℕ))),
      (∀ t, 0 < binnedTotalInfectivity I w t →
        binnedInstantaneousReproduction β t = I t / binnedTotalInfectivity I w t) ∧
      (∀ t, binnedCaseReproduction β t =
        ∑' j : ℕ, w (j + 1) * binnedInstantaneousReproduction β (t + (j + 1 : ℕ))) ∧
      (∀ t, (∀ j : ℕ, 0 < binnedTotalInfectivity I w (t + (j + 1 : ℕ))) →
        binnedCaseReproduction β t =
          ∑' j : ℕ, w (j + 1) * I (t + (j + 1 : ℕ)) /
            binnedTotalInfectivity I w (t + (j + 1 : ℕ))))
    := by
  refine ⟨?_, ?_⟩
  · intro I Φ w β _ _ hw hw_integrable hw_mass hsep _ _ hrenewal
    have hR : ∀ t, instantaneousReproduction β t = Φ t := fun t => by
      rw [instantaneousReproduction,
        setIntegral_congr_fun measurableSet_Ici (fun τ hτ => hsep t τ hτ), integral_const_mul,
        hw_mass, mul_one]
    have hI_eq : ∀ t, I t = Φ t * totalInfectivity I w t := fun t => by
      rw [hrenewal t, totalInfectivity, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
      simp only [hsep t τ hτ]
      ring
    have h2 : ∀ t, 0 < totalInfectivity I w t →
        instantaneousReproduction β t = I t / totalInfectivity I w t := fun t hT => by
      rw [hR, eq_div_iff hT.ne']
      exact (hI_eq t).symm
    have h3 : ∀ t, caseReproduction β t =
        ∫ τ in Ici (0 : ℝ), instantaneousReproduction β (t + τ) * w τ := fun t => by
      rw [caseReproduction]
      refine setIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
      simp only [hR, hsep _ τ hτ]
    refine ⟨fun t τ hτ => by rw [hR, hsep t τ hτ], h2, h3, ?_⟩
    intro r hI0 hexp hmoment
    set M := ∫ τ in Ici (0 : ℝ), Real.exp (-r * τ) * w τ with hM_def
    have hnn : 0 ≤ᵐ[volume.restrict (Ici (0 : ℝ))] fun τ => Real.exp (-r * τ) * w τ :=
      (ae_restrict_iff' measurableSet_Ici).2
        (Filter.Eventually.of_forall fun τ hτ => mul_nonneg (Real.exp_pos _).le (hw τ hτ))
    have hMpos : 0 < M := by
      refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun h0 => ?_)
      have hz := (setIntegral_eq_zero_iff_of_nonneg_ae hnn hmoment).1 h0.symm
      have hw0 : ∫ τ in Ici (0 : ℝ), w τ = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [hz] with τ hτ
        simpa [(Real.exp_pos _).ne'] using hτ
      rw [hw_mass] at hw0
      exact one_ne_zero hw0
    have hT : ∀ t, totalInfectivity I w t = I 0 * Real.exp (r * t) * M := fun t => by
      rw [totalInfectivity, hM_def, ← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ici (fun τ _ => ?_)
      rw [hexp (t - τ), show r * (t - τ) = r * t + -r * τ by ring, Real.exp_add]
      ring
    have hRc : ∀ t, instantaneousReproduction β t = 1 / M := fun t => by
      have hTpos : 0 < totalInfectivity I w t := by
        rw [hT t]
        exact mul_pos (mul_pos hI0 (Real.exp_pos _)) hMpos
      have hI0' := hI0.ne'
      have hM' := hMpos.ne'
      have he := (Real.exp_pos (r * t)).ne'
      rw [h2 t hTpos, hT t, hexp t]
      field_simp
    have hCase : ∀ t, caseReproduction β t = 1 / M := fun t => by
      rw [h3 t]
      simp_rw [hRc]
      rw [integral_const_mul, hw_mass, mul_one]
    have hmgf : ProbabilityTheory.mgf id (generationIntervalMeasure w) (-r) = M := by
      rw [ProbabilityTheory.mgf, generationIntervalMeasure,
        integral_withDensity_eq_integral_toReal_smul₀ (f := fun τ => ENNReal.ofReal (w τ))
          (ENNReal.measurable_ofReal.comp_aemeasurable hw_integrable.aemeasurable)
          (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      refine setIntegral_congr_fun measurableSet_Ici (fun τ hτ => ?_)
      simp only [id, smul_eq_mul, ENNReal.toReal_ofReal (hw τ hτ)]
      ring
    intro t
    refine ⟨by rw [hRc, hCase], hCase t, ?_⟩
    rw [MathlibExt.Biology.Epidemiology.EulerLotka.reproductionNumber, hmgf, hCase t, one_div]
  · intro I Φ w β _ _ _ _ hw_mass hsep _ _ hrenewal
    have hR : ∀ t, binnedInstantaneousReproduction β t = Φ t := fun t => by
      rw [binnedInstantaneousReproduction,
        tsum_congr (fun j => hsep t (j + 1) (Nat.le_add_left 1 j)), tsum_mul_left, hw_mass,
        mul_one]
    have hI_eq : ∀ t, I t = Φ t * binnedTotalInfectivity I w t := fun t => by
      rw [hrenewal t, binnedTotalInfectivity, ← tsum_mul_left]
      refine tsum_congr fun j => ?_
      rw [hsep t (j + 1) (Nat.le_add_left 1 j)]
      ring
    have h1 : ∀ t, 0 < binnedTotalInfectivity I w t →
        binnedInstantaneousReproduction β t = I t / binnedTotalInfectivity I w t := fun t hT => by
      rw [hR, eq_div_iff hT.ne']
      exact (hI_eq t).symm
    have h2 : ∀ t, binnedCaseReproduction β t =
        ∑' j : ℕ, w (j + 1) * binnedInstantaneousReproduction β (t + (j + 1 : ℕ)) := fun t => by
      rw [binnedCaseReproduction]
      refine tsum_congr fun j => ?_
      rw [hsep _ _ (Nat.le_add_left 1 j), hR, mul_comm]
    refine ⟨h1, h2, fun t hpos => ?_⟩
    rw [h2 t]
    refine tsum_congr fun j => ?_
    rw [h1 _ (hpos j), mul_div_assoc]

end WantedExt.Biology.Epidemiology
