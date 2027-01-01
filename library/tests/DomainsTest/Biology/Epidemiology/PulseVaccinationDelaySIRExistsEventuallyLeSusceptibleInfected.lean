/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationDelaySIRExistsEventuallyLeSusceptibleInfected

/-!
# Tests for permanence with pulse vaccination and distributed delay

With birth and death rate `8`, reproduction number `7`, a uniform delay kernel with
`h = τ = log 2 / 8`, and one third of the susceptibles vaccinated at each pulse, the parameters
are admissible, the persistence number is `7/4` and `R₀ < μ`. For all admissible parameters with
persistence number above `1` and `R₀ < μ`, and for solutions with `S` and `I` in `[0, 1]` on
`[-h, ∞)` and `0 < I 0`, the tests check both eventual lower bounds and rule out that `I` tends
to zero.
-/

open Filter Real Set
open scoped Topology
open Domains.Biology.Epidemiology.PulseVaccinationDelaySIR
open WantedExt.Biology.Epidemiology.PulseVaccinationDelaySIRWanted

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR

private noncomputable def permanenceParams : Params where
  μ := 8
  R₀ := 7
  h := log 2 / 8
  f := fun _ => 8 / log 2
  θ := 1 / 3
  τ := log 2 / 8

private theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

private theorem permanenceParams_admissible : permanenceParams.Admissible where
  μ_pos := by norm_num [permanenceParams]
  R₀_pos := by norm_num [permanenceParams]
  h_pos := div_pos log_two_pos (by norm_num)
  θ_pos := by norm_num [permanenceParams]
  θ_lt_one := by norm_num [permanenceParams]
  τ_pos := div_pos log_two_pos (by norm_num)
  kernel := by
    refine ⟨fun _ _ => div_nonneg (by norm_num) log_two_pos.le, intervalIntegrable_const, ?_⟩
    simp only [permanenceParams, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [log_two_pos.ne']

private theorem permanenceParams_persistenceNumber :
    permanenceParams.persistenceNumber = 7 / 4 := by
  have he : exp (-8 * (log 2 / 8)) = 1 / 2 := by
    rw [show -8 * (log 2 / 8) = -(log 2) by ring, exp_neg, exp_log (by norm_num)]
    norm_num
  simp only [Params.persistenceNumber, Params.eradicationNumber, permanenceParams, he]
  norm_num

example : permanenceParams.Admissible ∧ 1 < permanenceParams.persistenceNumber ∧
    permanenceParams.R₀ < permanenceParams.μ :=
  ⟨permanenceParams_admissible, by rw [permanenceParams_persistenceNumber]; norm_num,
    by norm_num [permanenceParams]⟩

private theorem eventually_mem_box {p : Params} (hp : p.Admissible)
    (hR : 1 < p.persistenceNumber) (hμ : p.R₀ < p.μ) :
    ∃ c > 0, ∀ S I : ℝ → ℝ, p.IsSolution S I →
      (∀ t, -p.h ≤ t → S t ∈ Icc 0 1) →
      (∀ t, -p.h ≤ t → I t ∈ Icc 0 1) →
      0 < I 0 → ∀ᶠ t in atTop, (S t, I t) ∈ Icc c 1 ×ˢ Icc c 1 := by
  obtain ⟨c, hc, hbound⟩ := exists_eventually_le_susceptible_infected p hp hR hμ
  refine ⟨c, hc, fun S I hsol hS hI hI₀ => ?_⟩
  filter_upwards [hbound S I hsol hS hI hI₀, eventually_ge_atTop (-p.h)] with t hlow ht
  exact ⟨⟨hlow.1, (hS t ht).2⟩, ⟨hlow.2, (hI t ht).2⟩⟩

example {p : Params} (hp : p.Admissible) (hR : 1 < p.persistenceNumber) (hμ : p.R₀ < p.μ)
    {S I : ℝ → ℝ} (hsol : p.IsSolution S I)
    (hS : ∀ t, -p.h ≤ t → S t ∈ Icc 0 1)
    (hI : ∀ t, -p.h ≤ t → I t ∈ Icc 0 1) (hI₀ : 0 < I 0) :
    ¬ Tendsto I atTop (𝓝 0) := by
  intro hzero
  obtain ⟨c, hc, hbound⟩ := eventually_mem_box hp hR hμ
  have hlt := hzero.eventually (gt_mem_nhds hc)
  have hle := (hbound S I hsol hS hI hI₀).mono fun _ ht => ht.2.1
  obtain ⟨t, ht, ht'⟩ := (hlt.and hle).exists
  exact (not_lt_of_ge (show c ≤ I t from ht')) ht

end DomainsTest.Biology.Epidemiology.PulseVaccinationDelaySIR
