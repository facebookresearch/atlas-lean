/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.DeNovoEvolutionaryRescueWanted
public import MathlibExt.Probability.BranchingProcess.LinearBirthDeath
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Data.Finset.Powerset
public import Domains.Biology.PopulationGenetics.MulticopyPlasmidGenerations
public import Domains.Biology.PopulationGenetics.MulticopyPlasmidEstablishment

/-! # Evolutionary rescue on two-copy versus single-copy plasmids -/

@[expose] public section

namespace WantedExt.Biology.TwoCopyVsSingleCopyRescueWanted

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- **Evolutionary rescue on two-copy versus single-copy plasmids.** Compare one-copy
(`n = 1`) and two-copy (`n = 2`) plasmids under deterministic wild-type decline
(`lambda0 < mu0`, shared across copy numbers: no plasmid cost), first-order mutation
(`ν = u * n`) and copy-dependent establishment probabilities `establishmentProb` feeding
the rescue model `IsRescueProcess` / `rescueProbability`.

*No dosage effect:* mutant homozygotes have the same rates `lambdaHom`, `muHom` for both
copy numbers, with `muHom < lambdaHom`, and the two-copy heterozygote has rates
`lambdaHet`, `muHet`. Heterozygotes no fitter than homozygotes in the birth–death ratio
(`lambdaHet / muHet ≤ lambdaHom / muHom`) gives `p_est(1) > p_est(2)`; more generally this
holds iff `muHet / lambdaHet > 2 / 3 * (muHom / lambdaHom)`. Rescue is likelier with two
copies iff `lambdaHet / muHet > 3 * R / (1 + 2 * R)` with `R = lambdaHom / muHom`, which
for `muHom = muHet = 1`, `lambdaHom = 1 + s`, `lambdaHet = 1 + α * s` reads
`1 / (3 + 2 * s) < α`.
*Dosage effect:* rates depend only on the number of mutant copies: a cell with one mutant
copy has rates `lambda1`, `mu1` for both copy numbers, with `mu1 < lambda1`, and the
two-copy cell with two mutant copies has rates `lambda2`, `mu2`, with `lambda1 ≤ lambda2`
and `mu2 ≤ mu1`. Then `p_est(2) > p_est(1)` iff `lambda2 / mu2 > (lambda1 / mu1) ^ 2`, and
rescue is always likelier with two copies.

Positive death rates, a positive heterozygote division rate (`0 < lambdaHet`) and the
`[0, 1]`-membership of the establishment probabilities are the source's standard
conditions needed to write the ratio forms and to feed the rescue model. Strict positivity
of `u`, `lambda0`, `Nbar` and `u * 2 ≤ 1` are the nondegenerate source regime of the
rescue comparison.

Source: M. Santer and H. Uecker, "Evolutionary Rescue and Drug Resistance on Multicopy
Plasmids", Genetics 215 (2020), 847–868, section "Analytical solutions for one and two
plasmid copies per cell", Equations 6, 7, 9 and 10,
https://doi.org/10.1534/genetics.119.303012. -/
public theorem_wanted two_copy_vs_single_copy_rescue {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (Nbar lambda0 mu0 u : ℝ)
    (hNbar : 0 < Nbar) (hlambda0 : 0 < lambda0) (hdecline : lambda0 < mu0)
    (hu : 0 < u) (hu2 : u * 2 ≤ 1) :
    (∀ (lambdaHom muHom lambdaHet muHet : ℝ)
      (birthS deathS birthD deathD : ℕ → ℝ) (p : ℕ → ℝ) (C₁ C₂ : ℝ≥0 → Ω → ℕ),
      muHom < lambdaHom →
      0 < muHom → 0 < muHet → 0 < lambdaHet →
      (∀ i ≤ 1, 0 ≤ birthS i) → (∀ i ≤ 1, 0 ≤ deathS i) →
      (∀ i ≤ 2, 0 ≤ birthD i) → (∀ i ≤ 2, 0 ≤ deathD i) →
      birthS 0 = lambda0 → deathS 0 = mu0 →
      birthS 1 = lambdaHom → deathS 1 = muHom →
      birthD 0 = lambda0 → deathD 0 = mu0 →
      birthD 1 = lambdaHet → deathD 1 = muHet →
      birthD 2 = lambdaHom → deathD 2 = muHom →
      p 1 = MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS →
      p 2 = MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD →
      p 1 ∈ Icc 0 1 → p 2 ∈ Icc 0 1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C₁ Nbar lambda0 mu0 (u * 1) (p 1) →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P C₂ Nbar lambda0 mu0 (u * 2) (p 2) →
      (MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD ↔
        muHet / lambdaHet > 2 / 3 * (muHom / lambdaHom)) ∧
      (lambdaHet / muHet ≤ lambdaHom / muHom →
        MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birthS deathS >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birthD deathD) ∧
      (DeNovoEvolutionaryRescueWanted.rescueProbability P C₂ >
          DeNovoEvolutionaryRescueWanted.rescueProbability P C₁ ↔
        lambdaHet / muHet > 3 * (lambdaHom / muHom) / (1 + 2 * (lambdaHom / muHom))) ∧
      (∀ s α : ℝ, muHom = 1 → muHet = 1 → lambdaHom = 1 + s → lambdaHet = 1 + α * s →
        (DeNovoEvolutionaryRescueWanted.rescueProbability P C₂ >
          DeNovoEvolutionaryRescueWanted.rescueProbability P C₁ ↔
          1 / (3 + 2 * s) < α))) ∧
    ∀ (lambda1 mu1 lambda2 mu2 : ℝ)
      (birth1 death1 birth2 death2 : ℕ → ℝ) (q : ℕ → ℝ) (D₁ D₂ : ℝ≥0 → Ω → ℕ),
      mu1 < lambda1 →
      0 < mu1 → 0 < mu2 →
      lambda1 ≤ lambda2 → mu2 ≤ mu1 →
      (∀ i ≤ 1, 0 ≤ birth1 i) → (∀ i ≤ 1, 0 ≤ death1 i) →
      (∀ i ≤ 2, 0 ≤ birth2 i) → (∀ i ≤ 2, 0 ≤ death2 i) →
      birth1 0 = lambda0 → death1 0 = mu0 →
      birth1 1 = lambda1 → death1 1 = mu1 →
      birth2 0 = lambda0 → death2 0 = mu0 →
      birth2 1 = lambda1 → death2 1 = mu1 →
      birth2 2 = lambda2 → death2 2 = mu2 →
      q 1 = MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birth1 death1 →
      q 2 = MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birth2 death2 →
      q 1 ∈ Icc 0 1 → q 2 ∈ Icc 0 1 →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P D₁ Nbar lambda0 mu0 (u * 1) (q 1) →
      DeNovoEvolutionaryRescueWanted.IsRescueProcess P D₂ Nbar lambda0 mu0 (u * 2) (q 2) →
      (MulticopyPlasmidEstablishmentWanted.establishmentProb 2 birth2 death2 >
          MulticopyPlasmidEstablishmentWanted.establishmentProb 1 birth1 death1 ↔
        lambda2 / mu2 > (lambda1 / mu1) ^ 2) ∧
      DeNovoEvolutionaryRescueWanted.rescueProbability P D₂ >
        DeNovoEvolutionaryRescueWanted.rescueProbability P D₁

end WantedExt.Biology.TwoCopyVsSingleCopyRescueWanted
