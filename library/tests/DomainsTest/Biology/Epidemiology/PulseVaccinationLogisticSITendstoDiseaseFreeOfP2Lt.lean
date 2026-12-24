/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP2Lt

/-!
# Convergence above the infection threshold

The vaccination fraction is midway between the two thresholds. The tests recover the
positive limit of the susceptible levels just after pulses and extinction at all times.
-/

open Filter Topology
open Domains.Biology.Epidemiology.PulseVaccinationLogisticSI
open WantedExt.Biology.Epidemiology.PulseVaccinationLogisticSIWanted

namespace DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt

private def parameters : Params := ⟨2, 1, 1, 0⟩

private noncomputable def fraction : ℝ := (parameters.p₂ 1 + parameters.p₁ 1) / 2

private theorem thresholds : parameters.p₂ 1 < fraction ∧ fraction < parameters.p₁ 1 := by
  have h := parameters.p₂_lt_p₁ (T := 1) (by norm_num) (by norm_num
    [parameters, Params.criticalLevel])
  unfold fraction
  constructor <;> linarith

example {S I : ℝ → ℝ} (h : parameters.IsSolution 1 fraction S I)
    (hS : ∀ t, 0 ≤ t → 0 ≤ S t) (hI : ∀ t, 0 ≤ t → 0 ≤ I t) (hS0 : 0 < S 0) :
    (∃ l : ℝ, 0 < l ∧ Tendsto (fun n : ℕ => S n) atTop (𝓝 l)) ∧
      ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ t ≥ t₀, I t < ε := by
  obtain ⟨hSusceptible, hInfected⟩ := tendsto_diseaseFree_of_p₂_lt parameters
    (by norm_num [parameters]) (by norm_num [parameters]) (by norm_num [parameters])
    (by norm_num [parameters, Params.criticalLevel]) (by norm_num)
    thresholds.1 thresholds.2 h hS hI hS0
  refine ⟨⟨parameters.fixedPoint 1 fraction,
    (parameters.fixedPoint_pos_iff (by norm_num [parameters]) (by norm_num)).2 thresholds.2,
    ?_⟩, ?_⟩
  · have hPeriod : Function.Periodic (parameters.diseaseFree 1 fraction) 1 :=
      parameters.diseaseFree_add_period (by norm_num)
    have hPulse (n : ℕ) : parameters.diseaseFree 1 fraction n =
        parameters.fixedPoint 1 fraction := by
      induction n with
      | zero =>
        simpa only [Nat.cast_zero] using parameters.diseaseFree_zero (T := 1) (p := fraction)
          (by norm_num [parameters]) (by norm_num)
      | succ n hn => simpa only [Nat.cast_succ, hPeriod n] using hn
    have hSeq := hSusceptible.comp (tendsto_natCast_atTop_atTop (R := ℝ))
    have hSum := hSeq.add_const (parameters.fixedPoint 1 fraction)
    simpa only [Function.comp_apply, hPulse, sub_add_cancel, zero_add] using hSum
  · intro ε hε
    exact eventually_atTop.1 (hInfected.eventually (gt_mem_nhds hε))

end DomainsTest.Biology.Epidemiology.PulseVaccinationLogisticSITendstoDiseaseFreeOfP₂Lt
