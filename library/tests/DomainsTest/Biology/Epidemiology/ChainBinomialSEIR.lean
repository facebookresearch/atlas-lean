/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.ChainBinomialSEIR

/-!
# Concrete chain-binomial SEIR tests

`DomainsTest.Biology.Epidemiology.ChainBinomialSEIR.concrete_day` uses the proved correspondence
on independent, nonzero binomial and Poisson draws.
`DomainsTest.Biology.Epidemiology.ChainBinomialSEIR.rounding_cases` checks nearest rounding,
capping, and simultaneous state updates.

## References

S. Lai, N. W. Ruktanonchai, L. Zhou et al., "Effect of non-pharmaceutical interventions
to contain COVID-19 in China", Nature 585 (2020), Methods, "Data analysis", subsection
"Exposure, infection, and recovery", https://doi.org/10.1038/s41586-020-2293-x.
-/

@[expose] public section

namespace DomainsTest.Biology.Epidemiology.ChainBinomialSEIR

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology
open WantedExt.Biology.ChainBinomialSEIRWanted
open MathlibExt.Biology.Epidemiology

private noncomputable def probability (a : ℝ) (ha : 0 < a) : unitInterval :=
  ⟨1 - Real.exp (-a), sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)),
    by linarith [Real.exp_pos (-a)]⟩

private noncomputable def law (i : Fin 2 ⊕ Fin 2) : Measure ℕ :=
  match i with
  | .inl j => if j = 0 then binomial 2 (probability 1 (by norm_num))
      else binomial 2 (probability 2 (by norm_num))
  | .inr _ => poissonMeasure 3

private instance (i : Fin 2 ⊕ Fin 2) : IsProbabilityMeasure (law i) := by
  cases i with
  | inl j => simp only [law]; split <;> infer_instance
  | inr j => simp only [law]; infer_instance

private noncomputable def P : Measure ((Fin 2 ⊕ Fin 2) → ℕ) := Measure.pi law

private instance : IsProbabilityMeasure P := by unfold P; infer_instance

/-- `DomainsTest.Biology.Epidemiology.ChainBinomialSEIR.concrete_day` constructs a nonzero
stochastic day on the patch `(3, 2, 2, 1, 8)` that preserves population and has
positive removal, progression, and unrounded transmission means. Its Euler coefficients,
reproduction number, and nearest-rounding counterexamples agree with the proved correspondence. -/
theorem concrete_day :
    ∃ P : Measure ((Fin 2 ⊕ Fin 2) → ℕ), IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P,
      let next := nextState 3 2 2 1
        (exposures (fun x => (round x).toNat) 3 8 (∑ m : Fin 2, ω (.inr m)))
        (ω (.inl 1)) (ω (.inl 0))
      next 0 + next 1 + next 2 + next 3 = 8) ∧
    (∫ ω, (ω (.inl 0) : ℝ) ∂P) = 2 * (1 - Real.exp (-1)) ∧
    (∫ ω, (ω (.inl 1) : ℝ) ∂P) = 2 * (1 - Real.exp (-2)) ∧
    (∫ ω, scaledOffspring 3 8 (∑ m : Fin 2, ω (.inr m)) ∂P) = 9 / 4 ∧
    HasDerivAt (fun a : ℝ => (2 : ℝ) * (1 - Real.exp (-a))) 2 0 ∧
    SEIR.seirField 3 2 1 8 0 ![3, 2, 2, 1] = ![-(9 / 4), 9 / 4 - 4, 4 - 2, 2] ∧
    NextGenerationMatrix.R0 !![0, 3; 0, 0] !![2, 0; -2, 1] = 3 ∧
    exposures (fun x => (round x).toNat) 3 8 1 = 0 ∧
    (Measure.dirac ((round (3 / 8 : ℝ)).toNat) : Measure ℕ) ≠
      binomial 1 ⟨3 / 8, by norm_num, by norm_num⟩ ∧
    Tendsto (fun a : ℝ =>
      (∫ k : ℕ, (exposures (fun x => (round x).toNat) 1 3 k : ℝ)
        ∂poissonMeasure ⟨max a 0, le_max_right a 0⟩) / a) (𝓝[>] 0) (𝓝 0) ∧
    (∫ k : ℕ, scaledOffspring 1 3 k ∂poissonMeasure 2) / 2 = 1 / 3 := by
  refine ⟨P, inferInstance, ?_⟩
  have hlaw : ∀ i : Fin 2 ⊕ Fin 2, HasLaw (fun ω => ω i) (law i) P :=
    fun i => (measurePreserving_eval law i).hasLaw
  have hi : iIndepFun (fun i ω => ω i) P := iIndepFun_pi (fun _ => aemeasurable_id)
  have h := step_and_mean_correspondence 3 2 2 1 8 (by norm_num) (by norm_num)
    3 2 1 (by norm_num) (by norm_num) (by norm_num)
    (probability 1 (by norm_num)) (probability 2 (by norm_num)) rfl rfl
    (fun x => (round x).toNat) P (fun i ω => ω i) hi
    (by simpa [law] using hlaw (.inl 0))
    (by simpa [law] using hlaw (.inl 1)) (fun m => hlaw (.inr m))
  rcases h with ⟨hn, _, _, _, hR, hI, hU, hd, _, hf, hR0, _, hround, hthin, ht, hu⟩
  refine ⟨?_, hR, hI, ?_, hd, ?_, ?_, hround 3 8 (by norm_num) (by norm_num),
    hthin ⟨3 / 8, by norm_num, by norm_num⟩ (by norm_num) (by norm_num), ht, ?_⟩
  · filter_upwards [hn] with ω hω
    exact hω.2.2.2.2
  · norm_num at hU
    exact hU
  · convert hf 0 using 1 <;> norm_num
  · simpa using hR0
  · have htwo := hu 2 (by norm_num)
    have heq : (⟨(2 : ℝ), by norm_num⟩ : NNReal) = 2 := by ext; rfl
    rw [heq] at htwo
    exact htwo

/-- `DomainsTest.Biology.Epidemiology.ChainBinomialSEIR.rounding_cases` distinguishes
nearest rounding for offspring counts zero, one, and two, and a large count
exercises the susceptible cap; nonzero simultaneous increments preserve the old-state update. -/
theorem rounding_cases :
    exposures (fun x => (round x).toNat) 1 3 0 = 0 ∧
    exposures (fun x => (round x).toNat) 1 3 1 = 0 ∧
    exposures (fun x => (round x).toNat) 1 3 2 = 1 ∧
    exposures (fun x => (round x).toNat) 3 8 100 = 3 ∧
    nextState 3 2 2 1 2 1 1 = ![1, 3, 2, 2] := by
  constructor
  · norm_num [exposures, scaledOffspring]
  constructor
  · norm_num [exposures, scaledOffspring, round_eq]
  constructor
  · norm_num [exposures, scaledOffspring, round_eq]
  constructor
  · norm_num [exposures, scaledOffspring, round_eq]
  · decide

end DomainsTest.Biology.Epidemiology.ChainBinomialSEIR
