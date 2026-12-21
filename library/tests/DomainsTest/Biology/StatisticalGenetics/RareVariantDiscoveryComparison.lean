/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.StatisticalGenetics.RareVariantDiscoveryComparison
import DomainsTest.Biology.StatisticalGenetics.RareVariantDiscovery
import Mathlib.Tactic.NormNum

/-!
# Tests of rare-variant discovery comparisons

Exact probabilities on finite product spaces and boundary cases for the discovery threshold.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.StatisticalGenetics.RareVariantDiscoveryComparison

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.RareVariantDiscoveryComparison
open DomainsTest.Biology.StatisticalGenetics.RareVariantDiscovery

/-- At least two of three independent Bernoulli trials of rate `1/4` succeed with probability
`5/32`. -/
example :
    let ν := bernoulliMeasure (1 : ℕ) 0 (⟨1 / 4, by norm_num, by norm_num⟩ : unitInterval)
    (Measure.pi fun _ : Fin 3 => ν).real {ω | 2 ≤ ∑ i : Fin 3, ω i} = 5 / 32 := by
  intro ν
  let μ := fun _ : Fin 3 => ν
  have hD (i : Fin 3) : IsBernoulliRV (Function.eval i) (Measure.pi μ) (1 / 4) :=
    ⟨by constructor <;> norm_num, (measurable_pi_apply i).aemeasurable,
      (measurePreserving_eval μ i).map_eq⟩
  have hi := iIndepFun_pi (μ := μ) (X := fun _ => (id : ℕ → ℕ)) (fun _ => aemeasurable_id)
  rw [iid_discovery_probability (D := fun i => Function.eval i) hD hi measurable_pi_apply 2]
  rw [show Finset.Icc 2 3 = {2, 3} from rfl, Finset.sum_pair (by decide)]
  norm_num [Nat.choose]

/-- On the two-sample fair-coordinate allele model, the indicator count has binomial law with
parameter `7/16`, not the single-chromosome parameter `1/4`. -/
example :
    let D := fun i => (alleleEvent i 0 ∩ coverageEvent i 0) ∪ (alleleEvent i 1 ∩ coverageEvent i 1)
    HasLaw (fun ω => ∑ i, (D i).indicator (fun _ => (1 : ℕ)) ω)
      (binomial 2 ⟨7 / 16, by norm_num, by norm_num⟩) alleleModel := by
  intro D
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  obtain ⟨-, hq, hlaw, -⟩ := allele_detection_law half half alleleEvent coverageEvent
    (fun _ _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const)
    (fun _ _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const) alleleModel_hyp
    (fun _ _ => measureReal_coord _ _) (fun _ _ => measureReal_coord _ _)
  convert hlaw using 2
  norm_num [half]

/-- A two-sample allele study requiring one detection dominates a single-sample genotype study
at the same frequency and coverage, both `1/2`, on two separate coordinate product spaces. -/
example :
    let p := fun _ : Fin 1 ⊕ (Fin 1 × Fin 2) => (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)
    let G : Fin 1 → Set (Fin 1 ⊕ (Fin 1 × Fin 2) → Bool) := fun i => {ω | ω (.inl i) = true}
    let C : Fin 1 → Fin 2 → Set (Fin 1 ⊕ (Fin 1 × Fin 2) → Bool) :=
      fun i j => {ω | ω (.inr (i, j)) = true}
    (bernoulliProduct p).real {ω | 1 ≤ {i | ω ∈ G i ∩ C i 0 ∩ C i 1}.ncard} ≤
      alleleModel.real {ω | 1 ≤ {i | ω ∈ (alleleEvent i 0 ∩ coverageEvent i 0) ∪
        (alleleEvent i 1 ∩ coverageEvent i 1)}.ncard} := by
  intro p G C
  have hg : iIndepSet (Sum.elim G (Function.uncurry C)) (bernoulliProduct p) := by
    convert iIndepSet_coord p using 1
    ext (i | ⟨i, j⟩) <;> rfl
  apply genotype_discovery_le_allele (φ := 1 / 2) (c := 1 / 2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by decide) le_rfl
    G C alleleEvent coverageEvent _ _ _ _ hg alleleModel_hyp
  all_goals first
    | exact fun _ _ => measureReal_coord _ _
    | exact fun _ => measureReal_coord _ _
    | exact fun _ _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const
    | exact fun _ => measurableSet_eq_fun (measurable_pi_apply _) measurable_const

example : binomTail 0 0 0 = 1 ∧ binomTail 0 1 1 = 0 :=
  ⟨binomTail_zero 0 0, binomTail_of_lt (by decide) 1⟩

example : binomTail 3 2 (1 / 20) ≤ binomTail 5 1 (19 / 100) := by
  apply discovery_tail_mono <;> norm_num

end DomainsTest.Biology.StatisticalGenetics.RareVariantDiscoveryComparison
