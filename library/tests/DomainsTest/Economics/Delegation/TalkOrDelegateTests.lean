/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Delegation.TalkOrDelegate
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-!
# Tests for talking or delegating

* The babbling profile, where every type sends the message $1/2$ and the receiver takes the action
  $1/2$, is an equilibrium of the Crawford–Sobel model for every bias, so the equilibria compared
  below exist.
* Bias $1/20$, which is below $1/(2\sqrt 3)$: the babbling equilibrium gives the receiver less than
  the payoff $-1/400$ of full delegation; the cap $19/20$ gives $-7/3000$.
* Bias $2/5$, which is below $1/2$ but above $1/(2\sqrt 3)$: the only equilibrium payoff is $-1/12$,
  above the payoff $-4/25$ of full delegation, and the cap $3/5$ gives $-28/375$, above $-1/12$.

The examples take any response of the expert and any equilibrium of advice; every other hypothesis
is proved.
-/

namespace DomainsTest.Economics.TalkOrDelegate

open MeasureTheory ProbabilityTheory Set Domains.Economics.NoisyCheapTalk
  Domains.Economics.TalkOrDelegate

-- For every bias `b`, every type sending the message 1/2 and the receiver taking the action 1/2
-- form an equilibrium of the model without noise.
private theorem isEquilibrium_babbling (b : ℝ) :
    IsEquilibrium b 0 (Kernel.const ℝ (Measure.dirac (1 / 2))) (fun _ => 1 / 2) where
  isMarkovKernel := inferInstance
  messages θ := by
    rw [Kernel.const_apply, Measure.dirac_apply' _ measurableSet_Icc.compl]
    simp only [indicator_apply, mem_compl_iff, mem_Icc]
    norm_num
  measurable := measurable_const
  mem_Icc _ _ := ⟨by norm_num, by norm_num⟩
  sender _ _ := Filter.Eventually.of_forall fun _ _ _ => le_rfl
  bayes B hB := by
    simp only [law, sub_zero, ENNReal.ofReal_one, one_smul, ENNReal.ofReal_zero, zero_smul,
      add_zero]
    rw [Measure.compProd_const, Measure.prod_dirac,
      setIntegral_map (measurable_snd hB) (by fun_prop) (by fun_prop)]
    by_cases h : (1 / 2 : ℝ) ∈ B
    · have hu : (fun x : ℝ => (x, (1 / 2 : ℝ))) ⁻¹' (Prod.snd ⁻¹' B) = univ := by
        ext x; simp only [mem_preimage, mem_univ, iff_true]; exact h
      rw [hu, Measure.restrict_univ]
      unfold unif
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const]
      simp
    · have he : (fun x : ℝ => (x, (1 / 2 : ℝ))) ⁻¹' (Prod.snd ⁻¹' B) = ∅ := by
        ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false]; exact h
      rw [he, Measure.restrict_empty, integral_zero_measure]

-- Bias 1/20: babbling gives the receiver strictly less than the payoff -1/400 of full delegation.
example : payoffR 0 (Kernel.const ℝ (Measure.dirac (1 / 2))) (fun _ => 1 / 2) < -(1 / 20) ^ 2 := by
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb : (1 / 20 : ℝ) < 1 / (2 * Real.sqrt 3) := by
    rw [lt_div_iff₀ (by positivity)]; nlinarith
  exact ((delegate_beats_talk (by norm_num) hb).2 _ _ (isEquilibrium_babbling _)).1

-- Bias 1/20: the cap 19/20 gives the receiver -7/3000.
example {g : ℝ → ℝ} (hg : Economics.delegationResponse unif id (fun t _ => -t ^ 2) (1 / 20) 1
    (Icc 0 (1 - 1 / 20)) g) : Economics.delegationPayoff unif id g = -7 / 3000 := by
  rw [delegationPayoff_cap (by norm_num) (by norm_num) hg]
  norm_num

-- Bias 2/5: every equilibrium gives the receiver -1/12, more than the -4/25 of full delegation and
-- less than the -28/375 of the cap 3/5.
example (σ : Kernel ℝ ℝ) (ρ : ℝ → ℝ) (h : IsEquilibrium (2 / 5) 0 σ ρ) :
    payoffR 0 σ ρ = -1 / 12 ∧ -(2 / 5 : ℝ) ^ 2 < payoffR 0 σ ρ ∧
      payoffR 0 σ ρ < -((2 / 5) ^ 2 - 4 * (2 / 5) ^ 3 / 3) ∧
      -((2 / 5 : ℝ) ^ 2 - 4 * (2 / 5) ^ 3 / 3) = -28 / 375 := by
  obtain ⟨K, hK, hKb, hpay⟩ := cs_payoff (by norm_num) h
  have hK1 : K = 1 := by
    by_contra hne
    have : (2 : ℝ) ≤ K := by exact_mod_cast (by omega : 2 ≤ K)
    nlinarith
  have hR : payoffR 0 σ ρ = -1 / 12 := by rw [hpay, hK1]; norm_num
  refine ⟨hR, by rw [hR]; norm_num, (cap_beats_talk (by norm_num) (by norm_num)).2 σ ρ h, by
    norm_num⟩

end DomainsTest.Economics.TalkOrDelegate
