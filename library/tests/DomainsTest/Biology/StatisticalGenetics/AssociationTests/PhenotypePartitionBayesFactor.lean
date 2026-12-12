/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.PhenotypePartitionBayesFactor
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for partition Bayes factors for direct and indirect phenotype association

Two traits (`Fin 2`) and two non-null partitions (`Fin 2`): a conditional test
(`U = {0}`, `D = {1}`, `I = ∅`) and a univariate test (`U = ∅`, `D = {0}`,
`I = {1}`). Constant densities give null likelihood `70` along both splits and
association likelihoods `42` and `84`, hence Bayes factors `3/5` and `6/5`;
with weights `1/2` and `1/2` the mixture likelihood is `63` and the averaged
Bayes factor is `9/10 ≠ 1`. With priors `1/4` and `3/4` the posterior odds are
`27/10` (prior odds `3`) and the null posterior is `70/259 ≠ 1/4`, so the data
moves the posterior. Each trait's marginals over `U`, `D` and `I` sum to `1`.

Source: M. Stephens, "A unified framework for association analysis with multiple
related phenotypes", PLoS ONE 8(7) (2013) e65245, conditions C1–C2 and Eqs (1), (2),
(5)–(9), `https://doi.org/10.1371/journal.pone.0065245`; correction, PLoS ONE 14(3) (2019)
e0213951 (to Eq (4), used in deriving Eq (7)).
-/

namespace DomainsTest.Biology.PhenotypePartitionBayesFactor

open WantedExt.Biology.PhenotypePartitionBayesFactorWanted

/-- A conditional test (`k = 0`) and a univariate test (`k = 1`) on two traits. -/
private def γ : Fin 2 → TraitPartition (Fin 2)
  | 0 => ⟨{0}, {1}, ∅, by decide, by decide, by decide, by decide, by decide⟩
  | 1 => ⟨∅, {0}, {1}, by decide, by decide, by decide, by decide, by decide⟩

/-- Constant densities: null likelihood `2 * 5 * 7 = 70` on both splits,
association likelihoods `2 * 3 * 7 = 42` and `2 * 6 * 7 = 84`. -/
private def ρ : (k : Fin 2) → PartitionDensities (γ k) Unit Unit
  | 0 => ⟨fun _ => 2, fun _ _ _ => 3, fun _ _ => 5, fun _ _ _ => 7⟩
  | 1 => ⟨fun _ => 2, fun _ _ _ => 6, fun _ _ => 5, fun _ _ _ => 7⟩

private noncomputable def w : Fin 2 → ℝ := fun _ => 1 / 2

private def y : Fin 2 → Unit := fun _ => ()

private theorem hNonNull : ∀ k, (γ k).D ≠ ∅ := by
  intro k
  fin_cases k <;> decide

private theorem hU : ∀ k, 0 < (ρ k).pU (fun i ↦ y ↑i) := by
  intro k
  fin_cases k <;> norm_num [ρ]

private theorem hD : ∀ k, 0 ≤ (ρ k).pD (fun i ↦ y ↑i) (fun i ↦ y ↑i) () := by
  intro k
  fin_cases k <;> norm_num [ρ]

private theorem hD₀ : ∀ k, 0 < (ρ k).pD₀ (fun i ↦ y ↑i) (fun i ↦ y ↑i) := by
  intro k
  fin_cases k <;> norm_num [ρ]

private theorem hI :
    ∀ k, 0 < (ρ k).pI (fun i ↦ y ↑i) (fun i ↦ y ↑i) (fun i ↦ y ↑i) := by
  intro k
  fin_cases k <;> norm_num [ρ]

private theorem hw : ∀ k, 0 ≤ w k := by
  intro k
  norm_num [w]

private theorem hwnorm : ∑ k, w k = 1 := by
  simp only [Fin.sum_univ_two, w]
  norm_num

private theorem hπ₀ : (0 : ℝ) < 1 / 4 := by norm_num

private theorem hπ₁ : (0 : ℝ) < 3 / 4 := by norm_num

private theorem hπsum : (1 / 4 : ℝ) + 3 / 4 = 1 := by norm_num

private theorem hnull : ∀ k, nullLikelihood γ ρ y k = 70 := by
  intro k
  fin_cases k <;> norm_num [nullLikelihood, ρ]

set_option linter.defProp false in
private def hmain :=
  partitionBayesFactor_conditional_averaged_marginals
    γ ρ y () w (1 / 4) (3 / 4) 70
    hNonNull hU hD hD₀ hI hw hwnorm hπ₀ hπ₁ hπsum hnull

private theorem assoc0 : assocLikelihood γ ρ y () 0 = 42 := by
  norm_num [assocLikelihood, ρ]

private theorem assoc1 : assocLikelihood γ ρ y () 1 = 84 := by
  norm_num [assocLikelihood, ρ]

example : bayesFactor γ ρ y () 0 = 3 / 5 := by
  simpa [ρ] using hmain.1 0

example : bayesFactor γ ρ y () 1 = 6 / 5 := by
  simpa [ρ] using hmain.1 1

private theorem mix63 : mixtureLikelihood γ ρ y () w = 63 := by
  simp only [mixtureLikelihood, Fin.sum_univ_two]
  norm_num [w, assoc0, assoc1]

private theorem avg_val : averagedBayesFactor γ ρ y () w = 9 / 10 := by
  rw [← hmain.2.1, mix63]
  norm_num

example : averagedBayesFactor γ ρ y () w ≠ 1 := by
  rw [avg_val]
  norm_num

private theorem odds_val :
    posteriorAlt (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
      / posteriorNull (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
      = 27 / 10 := by
  rw [hmain.2.2.1, mix63]
  norm_num

example : posteriorAlt (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
      / posteriorNull (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
      ≠ 3 := by
  rw [odds_val]
  norm_num

private theorem nullpost_val :
    posteriorNull (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
      = 70 / 259 := by
  rw [mix63]
  norm_num [posteriorNull]

example : posteriorNull (1 / 4) (3 / 4) 70 (mixtureLikelihood γ ρ y () w)
    ≠ 1 / 4 := by
  rw [nullpost_val]
  norm_num

private theorem sum_wL :
    (∑ k, w k * (fun k ↦ assocLikelihood γ ρ y () k) k) = 63 := mix63

private theorem qnone : fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k) none = 70 / 259 := by
  simp only [fullPosterior, posteriorNull, sum_wL]
  norm_num

private theorem qsome0 : fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k) (some 0) = 63 / 259 := by
  simp only [fullPosterior, w, Fin.sum_univ_two, assoc0, assoc1]
  norm_num

private theorem qsome1 : fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k) (some 1) = 126 / 259 := by
  simp only [fullPosterior, w, Fin.sum_univ_two, assoc0, assoc1]
  norm_num

private theorem filtU0 :
    Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) ∈ (γ k).U) = {0} := by
  decide

private theorem filtD0 :
    Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) ∈ (γ k).D) = {1} := by
  decide

private theorem filtI0 :
    Finset.univ.filter (fun k : Fin 2 ↦ (0 : Fin 2) ∈ (γ k).I) = ∅ := by
  decide

private theorem filtU1 :
    Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) ∈ (γ k).U) = ∅ := by
  decide

private theorem filtD1 :
    Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) ∈ (γ k).D) = {0} := by
  decide

private theorem filtI1 :
    Finset.univ.filter (fun k : Fin 2 ↦ (1 : Fin 2) ∈ (γ k).I) = {1} := by
  decide

private theorem margU0 : marginalUnassoc γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 0 = 133 / 259 := by
  simp only [marginalUnassoc, filtU0, Finset.sum_singleton]
  rw [qnone, qsome0]
  norm_num

private theorem margD0 : marginalDirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 0 = 126 / 259 := by
  simp only [marginalDirect, filtD0, Finset.sum_singleton]
  exact qsome1

private theorem margI0 : marginalIndirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 0 = 0 := by
  simp only [marginalIndirect, filtI0, Finset.sum_empty]

private theorem margU1 : marginalUnassoc γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 1 = 70 / 259 := by
  simp only [marginalUnassoc, filtU1, Finset.sum_empty]
  rw [qnone]
  norm_num

private theorem margD1 : marginalDirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 1 = 63 / 259 := by
  simp only [marginalDirect, filtD1, Finset.sum_singleton]
  exact qsome0

private theorem margI1 : marginalIndirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
    (fun k ↦ assocLikelihood γ ρ y () k)) 1 = 126 / 259 := by
  simp only [marginalIndirect, filtI1, Finset.sum_singleton]
  exact qsome1

example : marginalUnassoc γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 0
    + marginalDirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 0
    + marginalIndirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 0 = 1 :=
  hmain.2.2.2 0

example : marginalUnassoc γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 1
    + marginalDirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 1
    + marginalIndirect γ (fullPosterior (1 / 4) (3 / 4) 70 w
      (fun k ↦ assocLikelihood γ ρ y () k)) 1 = 1 :=
  hmain.2.2.2 1

end DomainsTest.Biology.PhenotypePartitionBayesFactor
