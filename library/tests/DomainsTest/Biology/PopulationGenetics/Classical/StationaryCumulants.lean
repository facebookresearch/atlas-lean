/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Classical.StationaryCumulants
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for stationary cumulants under pure pleiotropy

`DomainsTest.Biology.StationaryCumulants.deterministic_mutation_term` evaluates the age
contributions for mutations with fitness effect one and trait effect two.

## Main results

`DomainsTest.Biology.StationaryCumulants.deterministic_mutation_cumulants` applies
`WantedExt.Biology.StationaryCumulantsWanted.stationary_cumulants_pure_pleiotropy` with
Poisson mean one to derive fitness-only, trait-only, and mixed cumulants, assuming probability
population laws, nonnegative negative log-fitness, an isogenic initial law, exponential
integrability, the selection-mutation recurrence, and the three required interchange conditions.

Source: T. Johnson and N. Barton, "Theoretical models of selection and mutation on
quantitative traits", Philosophical Transactions of the Royal Society B 360 (2005),
1411–1425, Appendix A(a), equations A1–A11,
https://doi.org/10.1098/rstb.2005.1667.
-/

@[expose] public section

namespace DomainsTest.Biology.StationaryCumulants

open MeasureTheory ProbabilityTheory Filter
open WantedExt.Biology.StationaryCumulantsWanted
open scoped NNReal Topology

private theorem deterministic_mutation_term (i : ℕ) (u v : ℝ) :
    mutationMGFTerm (Measure.dirac (1, 2)) i u v =
      Real.exp (-1) ^ i * (Real.exp (u + v * 2) - 1) := by
  simp only [mutationMGFTerm, jointMGF, mgf_dirac', one_mul, mul_one]
  rw [← Real.exp_nat_mul]
  have hn : (i : ℝ) * (-1) = -(i : ℝ) := by ring
  have hu : u - (i : ℝ) + v * 2 = -(i : ℝ) + (u + v * 2) := by ring
  rw [hn, hu, Real.exp_add, mul_sub, mul_one]
  simp only [zero_mul, add_zero]

private theorem deterministic_mutation_cumulants (f : ℕ → Measure (ℝ × ℝ))
    (hprob : ∀ n, IsProbabilityMeasure (f n))
    (hnonneg : ∀ n, ∀ᵐ p ∂f n, 0 ≤ p.1)
    (hisogenic : f 0 = Measure.dirac (0, 0))
    (hint : ∀ n u v, Integrable (fun q => Real.exp (u * q.1 + v * q.2)) (f n))
    (hrec : ∀ n u v, jointMGF (f (n + 1)) u v =
      jointMGF (f n) (u - 1) v / jointMGF (f n) (-1) 0 *
        Real.exp (Real.exp (u + v * 2) - 1))
    (hfitness : HasCumulantInterchanges (Measure.dirac (1, 2)) 1 0)
    (htrait : HasCumulantInterchanges (Measure.dirac (1, 2)) 0 1)
    (hmixed : HasCumulantInterchanges (Measure.dirac (1, 2)) 1 1) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      mixedDerivativeAtZero (fun u v => cgf (fun p => u * p.1 + v * p.2) μ 1) 1 0 =
        1 / (1 - Real.exp (-1)) ∧
      mixedDerivativeAtZero (fun u v => cgf (fun p => u * p.1 + v * p.2) μ 1) 0 1 =
        2 / (1 - Real.exp (-1)) ∧
      mixedDerivativeAtZero (fun u v => cgf (fun p => u * p.1 + v * p.2) μ 1) 1 1 =
        2 / (1 - Real.exp (-1)) := by
  have hs : ∀ p ∈ (Set.univ : Set (ℝ × ℝ)),
      Summable (fun i : ℕ => mutationMGFTerm (Measure.dirac (1, 2)) i p.1 p.2) := by
    intro p _
    simp_rw [deterministic_mutation_term]
    exact (summable_geometric_of_lt_one (Real.exp_pos (-1)).le
      (Real.exp_lt_one_iff.mpr (by norm_num))).mul_right _
  obtain ⟨μ, hμ, _, _, _, hκ⟩ := stationary_cumulants_pure_pleiotropy
    (Measure.dirac (1, 2)) 1 f hprob (by simp) hnonneg hisogenic Set.univ
    isOpen_univ (Set.mem_univ _) (fun _ _ => Set.mem_univ _)
    (by intro p _; exact integrable_dirac (by finiteness))
    (fun n p _ => hint n p.1 p.2)
    (by
      intro n p _
      simpa [jointMGF, mgf_dirac'] using hrec n p.1 p.2) hs
  refine ⟨μ, hμ, ?_, ?_, ?_⟩
  · simpa using hκ 1 0 (by decide) (by exact integrable_dirac (by finiteness)) hfitness
  · simpa using hκ 0 1 (by decide) (by exact integrable_dirac (by finiteness)) htrait
  · simpa using hκ 1 1 (by decide) (by exact integrable_dirac (by finiteness)) hmixed

end DomainsTest.Biology.StationaryCumulants
