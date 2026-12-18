/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationDelaySIRExistsEventuallyLeInfected
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Tests for the persistence of the infection under pulse vaccination with distributed delay

The persistence tests assume Theorem 2's admissible parameters, `R_* > 1`, and both
`S` and `I` in `[0,1]` on `[-h, ∞)`. For solutions with `I(0) > 0`, the infected fraction
does not tend to zero and one level `q` bounds the infected fractions of two such solutions
from below at all sufficiently large times. The infection-free periodic solution satisfies
the other hypotheses but has `I(0) = 0` and no positive lower bound. A concrete
admissible parameter set with `R_* > 1` (`μ = h = τ = 1`, `θ = 1/2`, `R₀ = 100` and the uniform
kernel on `[0, 1]`) instantiates the theorem.

## References

* S. Gao, Z. Teng, J. J. Nieto and A. Torres, "Analysis of an SIR epidemic model with pulse
  vaccination and distributed time delay", Journal of Biomedicine and Biotechnology 2007 (2007),
  64870, Section 3, Theorem 2 (Eq. (25)).
-/

open Real Filter Set Topology
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
open WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIRExistsEventuallyLeInfected

/-- Under Theorem 2's hypotheses, including `I(0) > 0`, the infected fraction does not
tend to zero. -/
theorem not_tendsto_infected_zero (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) {S I : ℝ → ℝ} (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1) (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1)
    (hI0 : 0 < I 0) : ¬ Tendsto I atTop (𝓝 0) := by
  obtain ⟨q, hq, hall⟩ := exists_eventually_le_infected p hp hR
  intro hlim
  have hev := hall S I hsol hS hI hI0
  have hsmall := hlim.eventually (gt_mem_nhds hq)
  obtain ⟨t, ht1, ht2⟩ := (hev.and hsmall).exists
  linarith

/-- The level `q` of Theorem 2 is uniform: it bounds two solutions from below at the same large
times. -/
theorem eventually_le_infected_of_two (p : Params) (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) :
    ∃ q > 0, ∀ S₁ I₁ S₂ I₂ : ℝ → ℝ, p.IsSolution S₁ I₁ → p.IsSolution S₂ I₂ →
      (∀ t, -p.h ≤ t → S₁ t ∈ Icc 0 1) → (∀ t, -p.h ≤ t → I₁ t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → S₂ t ∈ Icc 0 1) → (∀ t, -p.h ≤ t → I₂ t ∈ Icc 0 1) →
      0 < I₁ 0 → 0 < I₂ 0 → ∀ᶠ t in atTop, q ≤ min (I₁ t) (I₂ t) := by
  obtain ⟨q, hq, hall⟩ := exists_eventually_le_infected p hp hR
  refine ⟨q, hq, fun S₁ I₁ S₂ I₂ h₁ h₂ hS₁ hI₁ hS₂ hI₂ hI₁0 hI₂0 => ?_⟩
  filter_upwards [hall S₁ I₁ h₁ hS₁ hI₁ hI₁0, hall S₂ I₂ h₂ hS₂ hI₂ hI₂0] with t ht1 ht2
  exact le_min ht1 ht2

/-- The hypothesis `I(0) > 0` cannot be dropped: the infection-free periodic solution has values
in `[0, 1] × [0, 1]` and is not eventually bounded below by any `q > 0`. -/
theorem infectionFree_not_eventually_le (p : Params) (hp : p.Admissible) :
    p.IsSolution (fun t => p.periodicSusceptible (max t 0)) (fun _ => 0) ∧
      (∀ t, -p.h ≤ t → p.periodicSusceptible (max t 0) ∈ Icc 0 1) ∧
      (∀ t, -p.h ≤ t → (0 : ℝ) ∈ Icc 0 1) ∧
      ∀ q : ℝ, 0 < q → ¬ ∀ᶠ _t : ℝ in atTop, q ≤ 0 := by
  have hμ := hp.μ_pos
  refine ⟨p.isSolution_infectionFree hp, fun t _ => ⟨?_, ?_⟩, fun _ _ => ⟨le_rfl, zero_le_one⟩,
    fun q hq hev => ?_⟩
  · exact (MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_pos hμ hμ hp.τ_pos
      hp.θ_pos.le hp.θ_lt_one _).le
  · have h1 := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicSolution_le_periodicMax hμ.le hμ
      hp.τ_pos hp.θ_pos.le (max t 0)
    have h2 := MathlibExt.Analysis.ODE.ImpulsiveLinear.periodicMax_le hμ.le hμ hp.τ_pos
      hp.θ_pos.le
    rw [div_self hμ.ne'] at h2
    exact h1.trans h2
  · obtain ⟨t, ht⟩ := hev.exists
    linarith

/-- Concrete parameters: `μ = h = τ = 1`, `θ = 1/2`, `R₀ = 100` and the uniform kernel on
`[0, 1]`. -/
noncomputable def concreteParams : Params where
  μ := 1
  R₀ := 100
  h := 1
  f := fun _ => 1
  θ := 1 / 2
  τ := 1

theorem concreteParams_admissible : concreteParams.Admissible where
  μ_pos := by norm_num [concreteParams]
  R₀_pos := by norm_num [concreteParams]
  h_pos := by norm_num [concreteParams]
  θ_pos := by norm_num [concreteParams]
  θ_lt_one := by norm_num [concreteParams]
  τ_pos := by norm_num [concreteParams]
  kernel := ⟨fun _ _ => by norm_num [concreteParams], by simp [concreteParams],
    by simp [concreteParams]⟩

/-- For the concrete parameters, `R_* = 50 e^{-1} (1 - e^{-1}) / (1 - e^{-1} / 2) > 1`. -/
theorem one_lt_concreteParams_persistenceNumber : 1 < concreteParams.persistenceNumber := by
  have hp : concreteParams.persistenceNumber = (1 - 1 / 2) * exp (-1 * 1) *
      (100 * ((1 - exp (-1 * 1)) / (1 - (1 - 1 / 2) * exp (-1 * 1)))) := rfl
  rw [hp, show (-1 : ℝ) * 1 = -1 by norm_num]
  have hE : exp (-1) = (exp 1)⁻¹ := by rw [exp_neg]
  have he1 := exp_one_gt_d9
  have he2 := exp_one_lt_d9
  have hE1 : (0.36 : ℝ) < exp (-1) := by
    rw [hE, lt_inv_comm₀ (by norm_num) (exp_pos 1)]; linarith
  have hE2 : exp (-1) < (0.37 : ℝ) := by
    rw [hE, inv_lt_comm₀ (exp_pos 1) (by norm_num)]; linarith
  have hD : 0 < 1 - (1 - 1 / 2) * exp (-1) := by linarith
  have hfrac : 1 - exp (-1) ≤ (1 - exp (-1)) / (1 - (1 - 1 / 2) * exp (-1)) := by
    rw [le_div_iff₀ hD]; nlinarith
  calc (1 : ℝ) < (1 - 1 / 2) * exp (-1) * (100 * (1 - exp (-1))) := by
        nlinarith [mul_le_mul hE1.le (show (0.63 : ℝ) ≤ 1 - exp (-1) by linarith) (by norm_num)
          (by linarith)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfrac (by norm_num))
        (by positivity)

/-- Theorem 2 for the concrete parameters: one level `q > 0` bounds the infected fraction of every
solution with values in `[0, 1] × [0, 1]` and `I(0) > 0` from below at all large times. -/
theorem concreteParams_exists_eventually_le_infected :
    ∃ q > 0, ∀ S I : ℝ → ℝ, concreteParams.IsSolution S I →
      (∀ t, -concreteParams.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -concreteParams.h ≤ t → I t ∈ Icc 0 1) → 0 < I 0 → ∀ᶠ t in atTop, q ≤ I t :=
  exists_eventually_le_infected concreteParams concreteParams_admissible
    one_lt_concreteParams_persistenceNumber

/-- For the concrete admissible parameters with `R_* > 1`, the infected fraction does not
tend to zero if `I(0) > 0` and both fractions lie in `[0,1]` on `[-1, ∞)`. -/
theorem concreteParams_not_tendsto_infected_zero {S I : ℝ → ℝ}
    (hsol : concreteParams.IsSolution S I) (hS : ∀ t, -1 ≤ t → S t ∈ Icc 0 1)
    (hI : ∀ t, -1 ≤ t → I t ∈ Icc 0 1) (hI0 : 0 < I 0) : ¬ Tendsto I atTop (𝓝 0) :=
  not_tendsto_infected_zero concreteParams concreteParams_admissible
    one_lt_concreteParams_persistenceNumber hsol hS hI hI0

end DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIRExistsEventuallyLeInfected
