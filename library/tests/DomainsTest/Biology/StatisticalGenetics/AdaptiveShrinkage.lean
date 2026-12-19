/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AdaptiveShrinkage
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for adaptive shrinkage

Two estimates, a null component and a unit-variance slab, equal prior weights, unit standard
errors, and observations `2` and `-1` exercise the likelihood, posterior, optimization, and
conditional-law conclusions.

Source: M. Stephens, "False discovery rates: a new deal", Biostatistics 18 (2017), 275–294,
https://doi.org/10.1093/biostatistics/kxw041, Section 2, Equations (2.1)–(2.8).
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.AdaptiveShrinkage

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.AdaptiveShrinkageWanted
open scoped NNReal ENNReal

private def scales : Fin 2 → ℝ≥0 := ![0, 1]
private def errors : Fin 2 → ℝ≥0 := fun _ => 1
private noncomputable def weights : Fin 2 → ℝ := fun _ => 1 / 2
private def observations : Fin 2 → ℝ := ![2, -1]

private theorem weights_mem : weights ∈ simplex 1 := by
  rw [simplex, Convexity.StdSimplex.range_toFun_comp_weights]
  norm_num [weights, Fin.sum_univ_two]

private theorem scales_strictMono : StrictMono scales := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> norm_num [scales] at *

local notation "σ" => (![0, 1] : Fin 2 → ℝ≥0)
local notation "s" => (fun _ : Fin 2 => (1 : ℝ≥0))
local notation "π" => (fun _ : Fin 2 => (1 / 2 : ℝ))
local notation "x₀" => (![2, -1] : Fin 2 → ℝ)

 /-- The two-component model has positive spike and slab posterior weights at observation `2`,
with slab posterior mean `1` and variance `1 / 2`, and satisfies the model conclusions. -/
public theorem two_component_model {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (β βHat : Fin 2 → Ω → ℝ) (hβ : ∀ j, Measurable (β j))
    (hβHat : ∀ j, Measurable (βHat j)) (hindep : iIndepFun β μ)
    (hprior : ∀ j, μ.map (β j) = prior 1 σ π)
    (hsampling : condDistrib (fun ω j => βHat j ω) (fun ω j => β j ω) μ
      =ᵐ[μ.map (fun ω j => β j ω)]
        fun b => Measure.pi (fun j => gaussianReal (b j) (s j ^ 2))) :
    prior 1 σ π =
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2) • gaussianReal 0 1 ∧
    (∀ j, μ.map (βHat j) =
      ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 2) • gaussianReal 0 2) ∧
    likelihood 2 1 σ s x₀ π =
      ∏ j, ((1 / 2) * gaussianPDFReal 0 1 (x₀ j) +
        (1 / 2) * gaussianPDFReal 0 2 (x₀ j)) ∧
    μ.map (fun ω j => βHat j ω) = volume.withDensity (fun x : Fin 2 → ℝ =>
      ENNReal.ofReal (∏ j, ((1 / 2) * gaussianPDFReal 0 1 (x j) +
        (1 / 2) * gaussianPDFReal 0 2 (x j)))) ∧
    Real.log (likelihood 2 1 σ s x₀ π) =
      ∑ j, Real.log ((1 / 2) * gaussianPDFReal 0 1 (x₀ j) +
        (1 / 2) * gaussianPDFReal 0 2 (x₀ j)) ∧
    ConcaveOn ℝ (simplex 1) (fun ρ => Real.log (likelihood 2 1 σ s x₀ ρ)) ∧
    ConvexOn ℝ (simplex 1) (fun ρ => -Real.log
      (likelihood 2 1 σ s x₀ ρ)) ∧
    0 < likelihood 2 1 σ s x₀ π ∧
    (∑ k, posteriorWeights 1 σ π 1 2 k) = 1 ∧
    0 < posteriorWeights 1 σ π 1 2 0 ∧
    0 < posteriorWeights 1 σ π 1 2 1 ∧
    (∃ πHat ∈ simplex 1,
      (∀ ρ ∈ simplex 1, likelihood 2 1 σ s x₀ ρ ≤ likelihood 2 1 σ s x₀ πHat) ∧
      (∀ ρ ∈ simplex 1, -Real.log (likelihood 2 1 σ s x₀ πHat) ≤
        -Real.log (likelihood 2 1 σ s x₀ ρ))) ∧
    (∃ πHat ∈ simplex 1, 0 < πHat 0 ∧
      (∀ ρ ∈ simplex 1, likelihood 2 1 σ s x₀ ρ * ρ 0 ≤
        likelihood 2 1 σ s x₀ πHat * πHat 0) ∧
      (∀ ρ ∈ simplex 1, likelihood 2 1 σ s x₀ ρ = likelihood 2 1 σ s x₀ πHat →
        ρ 0 ≤ πHat 0)) ∧
    posterior 1 σ π 1 2 =
      ENNReal.ofReal (posteriorWeights 1 σ π 1 2 0) • Measure.dirac 0 +
        ENNReal.ofReal (posteriorWeights 1 σ π 1 2 1) • gaussianReal 1 (1 / 2) ∧
    iIndepFun βHat μ ∧
    (∀ j, condDistrib (β j) (βHat j) μ =ᵐ[μ.map (βHat j)]
      fun x => posterior 1 σ π 1 x) := by
  have h := adaptive_shrinkage_model μ 2 1 scales (by rfl) scales_strictMono errors
    (fun j => by norm_num [errors]) weights weights_mem β βHat hβ hβHat hindep hprior hsampling
  obtain ⟨hspike, hi, hmarg, hL, hjoint, hopt, hpost, hcond⟩ := h
  have hw := (hpost weights weights_mem 0 2).1
  have hsum : (∑ k, posteriorWeights 1 scales weights 1 2 k) = 1 := by
    rw [simplex, Convexity.StdSimplex.range_toFun_comp_weights] at hw
    exact hw.2
  have hpositive : ∀ k, 0 < posteriorWeights 1 scales weights 1 2 k := by
    intro k
    unfold posteriorWeights
    apply div_pos
    · apply mul_pos (by norm_num [weights])
      exact gaussianPDFReal_pos _ _ _ (by norm_num)
    · rw [Fin.sum_univ_two]
      apply add_pos
      · exact mul_pos (by norm_num [weights]) (gaussianPDFReal_pos _ _ _ (by norm_num [scales]))
      · exact mul_pos (by norm_num [weights]) (gaussianPDFReal_pos _ _ _ (by norm_num [scales]))
  obtain ⟨πHat, hπHat, hnull, hmax, htie⟩ := (hopt observations).2.2.2.2 1 (by norm_num)
  have hpenalty : ∀ ρ ∈ simplex 1, likelihood 2 1 scales errors observations ρ * ρ 0 ≤
      likelihood 2 1 scales errors observations πHat * πHat 0 := by
    simpa only [Real.rpow_one] using hmax
  have hp := (hpost weights weights_mem 0 2).2
  have hp' : posterior 1 scales weights 1 2 =
      ENNReal.ofReal (posteriorWeights 1 scales weights 1 2 0) • Measure.dirac 0 +
        ENNReal.ofReal (posteriorWeights 1 scales weights 1 2 1) • gaussianReal 1 (1 / 2) := by
    convert hp using 1 <;> norm_num [errors, scales, Fin.sum_univ_one]
  have hprior' : prior 1 scales weights =
      ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
        ENNReal.ofReal (1 / 2) • gaussianReal 0 1 := by
    simpa [weights, scales, Fin.sum_univ_one] using hspike
  have hmarg' : ∀ j, μ.map (βHat j) =
      ENNReal.ofReal (1 / 2) • gaussianReal 0 1 +
        ENNReal.ofReal (1 / 2) • gaussianReal 0 2 := by
    intro j
    rw [hmarg j]
    change (∑ k : Fin 2, ENNReal.ofReal (weights k) •
      gaussianReal 0 (scales k ^ 2 + errors j ^ 2)) = _
    rw [Fin.sum_univ_two]
    norm_num [weights, scales, errors]
  have hL' : ∀ x, likelihood 2 1 scales errors x weights =
      ∏ j, ((1 / 2) * gaussianPDFReal 0 1 (x j) + (1 / 2) * gaussianPDFReal 0 2 (x j)) := by
    intro x
    rw [hL weights weights_mem x]
    apply Finset.prod_congr rfl
    intro j _
    change (∑ k : Fin 2, weights k *
      gaussianPDFReal 0 (scales k ^ 2 + errors j ^ 2) (x j)) = _
    rw [Fin.sum_univ_two]
    norm_num [weights, scales, errors]
  have hjoint' : μ.map (fun ω j => βHat j ω) = volume.withDensity (fun x : Fin 2 → ℝ =>
      ENNReal.ofReal (∏ j, ((1 / 2) * gaussianPDFReal 0 1 (x j) +
        (1 / 2) * gaussianPDFReal 0 2 (x j)))) := by
    simpa only [hL'] using hjoint
  have hlog : Real.log (likelihood 2 1 scales errors observations weights) =
      ∑ j, Real.log ((1 / 2) * gaussianPDFReal 0 1 (observations j) +
        (1 / 2) * gaussianPDFReal 0 2 (observations j)) := by
    rw [hL' observations, Real.log_prod]
    intro j _
    exact ne_of_gt (add_pos
      (mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ (by norm_num)))
      (mul_pos (by norm_num) (gaussianPDFReal_pos _ _ _ (by norm_num))))
  exact ⟨hprior', hmarg', hL' observations, hjoint', hlog, (hopt observations).2.1,
    (hopt observations).2.2.1,
    (hopt observations).1 weights weights_mem |>.1, hsum,
    hpositive 0, hpositive 1, (hopt observations).2.2.2.1,
    ⟨πHat, hπHat, hnull, hpenalty, htie⟩, hp', hi,
    by
      change ∀ j, condDistrib (β j) (βHat j) μ =ᵐ[μ.map (βHat j)]
        fun x => posterior 1 scales weights 1 x
      simpa only [errors] using hcond⟩

end DomainsTest.Biology.StatisticalGenetics.AdaptiveShrinkage
