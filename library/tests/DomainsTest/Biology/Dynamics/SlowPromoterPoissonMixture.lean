/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.SlowPromoterPoissonMixture

/-! # Checks for the slow-promoter Poisson-mixture limit -/

open Filter Topology Matrix
open WantedExt.Biology.SlowPromoterPoissonMixtureWanted
open MathlibExt.Biology.Dynamics.SystemsBiology (poissonWeight)
open MathlibExt.Biology.Dynamics.StochasticCRNErgodicity (IsStationaryMasterSolution)

private def twoPromoters : Network 1 2 2 where
  production d _ := if d = 0 then 1 else 4
  degradation _ := 1
  multimerSize _ := 2
  association _ := 2
  dissociation _ := 1
  source r := r
  target r := if r = 0 then 1 else 0
  transcriptionFactor _ := 0
  binding r := r == 0
  promoterRate r := if r = 0 then 2 else 3

private noncomputable def mixtureWeight (d : Fin 2) : ℝ :=
  if d = 0 then 3 / 5 else 2 / 5

private theorem twoPromoters_means (d : Fin 2) :
    twoPromoters.proteinMean d = (fun _ => if d = 0 then 1 else 4) ∧
    twoPromoters.multimerMean d = (fun _ => if d = 0 then 1 else 16) := by
  fin_cases d <;> constructor <;> funext i <;>
    norm_num [Network.multimerMean, Network.proteinMean, twoPromoters]

example (pε : ℝ → State 1 2 → ℝ) (p₀ p₁ : State 1 2 → ℝ) {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hstationary : ∀ ε ∈ Set.Ioo 0 ε₀, twoPromoters.IsStationary ε (pε ε))
    (hunique : ∀ ε ∈ Set.Ioo 0 ε₀, ∀ p, twoPromoters.IsStationary ε p → p = pε ε)
    (hcoefficients : Summable (fun z => twoPromoters.rateWeight z * |p₀ z|) ∧
      Summable (fun z => twoPromoters.rateWeight z * |p₁ z|))
    (hmoments : ∀ ε ∈ Set.Ioo 0 ε₀, Summable (fun z => twoPromoters.rateWeight z * |pε ε z|))
    (hexpansion : Asymptotics.IsLittleO (𝓝[>] (0 : ℝ))
      (fun ε => twoPromoters.weightedMass (fun z => pε ε z - p₀ z - ε * p₁ z)) (fun ε => ε)) :
    (∀ d, (∀ x, 0 ≤ twoPromoters.conditionalLaw d x) ∧
      HasSum (twoPromoters.conditionalLaw d) 1 ∧
      IsStationaryMasterSolution twoPromoters.fastNetwork (twoPromoters.fastRates d)
        (twoPromoters.conditionalLaw d) ∧
      (∀ x, twoPromoters.conditionalLaw d x =
        poissonWeight (fun _ => if d = 0 then 1 else 4) (fun i => x (Sum.inl i)) *
        poissonWeight (fun _ => if d = 0 then 1 else 16) (fun i => x (Sum.inr i)))) ∧
    (∀ d, HasSum (fun x => twoPromoters.conditionalLaw d x * (x (Sum.inr 0) : ℝ))
      (if d = 0 then 1 else 16)) ∧
    (∀ d, HasSum (fun x => twoPromoters.conditionalLaw d x *
      twoPromoters.slowNetwork.propensity twoPromoters.promoterRate 0 x)
        (if d = 0 then 2 else 32) ∧
      HasSum (fun x => twoPromoters.conditionalLaw d x *
        twoPromoters.slowNetwork.propensity twoPromoters.promoterRate 1 x) 3) ∧
    ProbabilityTheory.IsRateMatrix twoPromoters.reducedGenerator ∧
    twoPromoters.reducedGenerator 0 0 = -2 ∧ twoPromoters.reducedGenerator 0 1 = 2 ∧
    twoPromoters.reducedGenerator 1 0 = 3 ∧ twoPromoters.reducedGenerator 1 1 = -3 ∧
    (∀ d, 0 ≤ mixtureWeight d) ∧ (∑ d, mixtureWeight d = 1) ∧
    mixtureWeight ᵥ* twoPromoters.reducedGenerator = 0 ∧
    (∀ z, p₀ z = mixtureWeight z.1 * twoPromoters.conditionalLaw z.1 z.2) ∧
    Tendsto (fun ε => ∑' z, |pε ε z - mixtureWeight z.1 * twoPromoters.conditionalLaw z.1 z.2|)
      (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    (∀ x, Tendsto (fun ε => proteinMarginal (pε ε) x) (𝓝[>] (0 : ℝ))
      (𝓝 ((3 / 5) * poissonWeight (fun _ => 1) x + (2 / 5) * poissonWeight (fun _ => 4) x))) := by
  have hk (d : Fin 2) (i : Fin 1) : 0 ≤ twoPromoters.production d i := by
    unfold twoPromoters
    dsimp
    split_ifs <;> norm_num
  have hchange (r : Fin 2) : twoPromoters.source r ≠ twoPromoters.target r := by
    fin_cases r <;> decide
  obtain ⟨hconditional, hmoment, havg, hrate, hentries, w, hnonneg, hsum,
    hwstat, hp, hlim, hmarg⟩ :=
    tendsto_stationary_poissonMixture (by decide) (by decide) twoPromoters hk
      (fun _ => by norm_num [twoPromoters]) (fun _ => by norm_num [twoPromoters])
      (fun _ => by norm_num [twoPromoters]) (fun _ => by norm_num [twoPromoters])
      (fun r => by fin_cases r <;> norm_num [twoPromoters]) hchange
      pε p₀ p₁ ε₀ hε₀ hstationary hunique hcoefficients hmoments hexpansion
  have h00 : twoPromoters.reducedGenerator 0 0 = -2 := by
    rw [hentries]
    norm_num [Fin.sum_univ_two, twoPromoters, Network.multimerMean, Network.proteinMean]
  have h01 : twoPromoters.reducedGenerator 0 1 = 2 := by
    rw [hentries]
    norm_num [Fin.sum_univ_two, twoPromoters, Network.multimerMean, Network.proteinMean]
  have h10 : twoPromoters.reducedGenerator 1 0 = 3 := by
    rw [hentries]
    norm_num [Fin.sum_univ_two, twoPromoters]
  have h11 : twoPromoters.reducedGenerator 1 1 = -3 := by
    rw [hentries]
    norm_num [Fin.sum_univ_two, twoPromoters]
  have hb := congrFun hwstat (1 : Fin 2)
  change (∑ d, w d * twoPromoters.reducedGenerator d 1) = 0 at hb
  rw [Fin.sum_univ_two, h01, h11] at hb
  have htotal : w 0 + w 1 = 1 := by simpa only [Fin.sum_univ_two] using hsum
  have hw₀ : w 0 = 3 / 5 := by linarith
  have hw₁ : w 1 = 2 / 5 := by linarith
  have hw : w = mixtureWeight := by
    funext d
    fin_cases d <;> norm_num [mixtureWeight, hw₀, hw₁]
  subst w
  refine ⟨?_, ?_, ?_, hrate, h00, h01, h10, h11, hnonneg, hsum, hwstat, hp, hlim, ?_⟩
  · intro d
    obtain ⟨hnonnegLaw, hmass, hmaster, hsplit⟩ := hconditional d
    refine ⟨hnonnegLaw, hmass, hmaster, fun x => ?_⟩
    simpa only [(twoPromoters_means d).1, (twoPromoters_means d).2] using hsplit x
  · intro d
    simpa only [(twoPromoters_means d).2] using hmoment d 0
  · intro d
    constructor
    · have h := havg d 0
      rw [(twoPromoters_means d).2] at h
      fin_cases d <;> norm_num [twoPromoters] at h ⊢ <;> exact h
    · simpa [twoPromoters] using havg d 1
  · intro x
    have h := hmarg x
    rw [Fin.sum_univ_two, (twoPromoters_means 0).1, (twoPromoters_means 1).1] at h
    simpa [mixtureWeight] using h
