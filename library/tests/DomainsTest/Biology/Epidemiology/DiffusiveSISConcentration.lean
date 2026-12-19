/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.DiffusiveSISConcentration

/-!
# Tests for concentration in the diffusive SIS model

These examples test the susceptible limit, the mass and first moment at a singleton
minimizer, and the zero boundary values and uniqueness of an interval profile.
-/

open Filter Topology
open scoped NNReal

namespace WantedExt.Biology.DiffusiveSISConcentrationWanted

section

variable {L dS N : ℝ} {β γ : ℝ → ℝ}
variable (hL : 0 < L) (hdS : 0 < dS) (hN : 0 < N)
variable (hβpos : ∀ x ∈ Set.Icc 0 L, 0 < β x) (hγpos : ∀ x ∈ Set.Icc 0 L, 0 < γ x)
variable (hβ : ContinuousOn β (Set.Icc 0 L)) (hγ : ContinuousOn γ (Set.Icc 0 L))
variable (hβH : ∃ C r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ HolderOnWith C r β (Set.Icc 0 L))
variable (hγH : ∃ C r : ℝ≥0, 0 < r ∧ r ≤ 1 ∧ HolderOnWith C r γ (Set.Icc 0 L))
variable (hk : ∃ x ∈ Set.Icc 0 L, ∃ y ∈ Set.Icc 0 L, riskFun β γ x ≠ riskFun β γ y)
variable (hm : riskMin β γ L < N / L)
variable (S I : ℝ → ℝ → ℝ)
variable (he : ∀ᶠ dI in 𝓝[>] (0 : ℝ), IsEndemicEquilibrium L dS dI N β γ (S dI) (I dI))

include hL hdS hN hβpos hγpos hβ hγ hβH hγH hk hm he

example {x : ℝ} (hx : x ∈ Set.Icc 0 L) :
    Tendsto (fun dI => S dI x) (𝓝[>] (0 : ℝ)) (𝓝 (riskMin β γ L)) :=
  (endemic_concentration_at_highest_risk hL hdS hN hβpos hγpos hβ hγ hβH hγH
    hk hm S I he).1.tendsto_at hx

example {x₀ : ℝ} (hx₀ : highestRiskSet β γ L = {x₀}) :
    Tendsto (fun dI => ∫ x in (0 : ℝ)..L, I dI x) (𝓝[>] (0 : ℝ))
      (𝓝 (N - L * riskMin β γ L)) ∧
    Tendsto (fun dI => ∫ x in (0 : ℝ)..L, I dI x * x) (𝓝[>] (0 : ℝ))
      (𝓝 ((N - L * riskMin β γ L) * x₀)) ∧
    TendstoLocallyUniformlyOn (fun dI x => I dI x) 0 (𝓝[>] (0 : ℝ))
      (Set.Icc 0 L \ {x₀}) := by
  obtain ⟨hweak, hlocal⟩ :=
    (endemic_concentration_at_highest_risk hL hdS hN hβpos hγpos hβ hγ hβH hγH
      hk hm S I he).2.1 x₀ hx₀
  exact ⟨by simpa using hweak (fun _ => 1) continuousOn_const,
    hweak id continuousOn_id, hlocal⟩

example {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < L)
    (hr : highestRiskSet β γ L = Set.Icc a b) :
    Tendsto (fun dI => I dI a) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    Tendsto (fun dI => I dI b) (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∃ p c, IsLimitProfile β dS a b c p (N - L * riskMin β γ L) ∧ 0 < p ((a + b) / 2) ∧
      Tendsto (fun dI => I dI ((a + b) / 2)) (𝓝[>] (0 : ℝ)) (𝓝 (p ((a + b) / 2))) ∧
      ∀ q c', IsLimitProfile β dS a b c' q (N - L * riskMin β γ L) →
        q ((a + b) / 2) = p ((a + b) / 2) ∧ c' = c := by
  obtain ⟨hout, p, c, hp, hlim, hunique⟩ :=
    (endemic_concentration_at_highest_risk hL hdS hN hβpos hγpos hβ hγ hβH hγH
      hk hm S I he).2.2 a b ha hab hb hr
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  have hmemb := Set.Ioo_subset_Icc_self hmid
  refine ⟨hout.tendsto_at (Or.inl ⟨ha.le, le_rfl⟩), hout.tendsto_at (Or.inr ⟨le_rfl, hb.le⟩),
    p, c, hp, hp.2.2.1 _ hmid, hlim.tendsto_at hmemb, ?_⟩
  intro q c' hq
  exact ⟨(hunique q c' hq).1 hmemb, (hunique q c' hq).2⟩

end

end WantedExt.Biology.DiffusiveSISConcentrationWanted
