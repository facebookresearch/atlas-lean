/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Omics.PoissonLogConcaveModel
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Tests for Poisson log-concave read counts

In `DomainsTest.Biology.PoissonLogConcave`, a Gaussian latent log-density,
a three-point grid, and a histogram with zero and positive read counts exercise
`WantedExt.Biology.PoissonLogConcaveWanted.poisson_log_concave_model`.
The tests cover the compound law, both normalizations, concavity, likelihood,
estimation, derivatives, Euclidean projection, and feasible accelerated updates.

Source: T. B. Hashimoto, M. D. Edwards and D. K. Gifford,
"Universal count correction for high-throughput sequencing", PLoS Computational Biology
10 (2014), e1003494, Results "Read counts in sequencing data are highly overdispersed"
and Methods "Poisson log-concave distributions",
https://doi.org/10.1371/journal.pcbi.1003494, PMCID PMC3945112.
-/

namespace DomainsTest.Biology.PoissonLogConcave

open MeasureTheory ProbabilityTheory
open Domains.Biology.Omics.PoissonLogConcave
open WantedExt.Biology.PoissonLogConcaveWanted

private def φ (r : ℝ) : ℝ := -r ^ 2

private def grid (q : Fin 3) : ℝ := (q : ℕ)

private noncomputable def counts : ℕ →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 3 1

private theorem φ_concave : ConcaveOn ℝ Set.univ φ :=
  (Even.convexOn_pow (𝕜 := ℝ) even_two).neg

private theorem φ_integrable : Integrable fun r => Real.exp (φ r) := by
  simpa [φ] using integrable_exp_neg_mul_sq (b := 1) one_pos

private theorem counts_support : counts.support = {0, 3} := by
  norm_num [counts, Finsupp.support_single_add_single]

example : counts 0 = 2 ∧ counts 3 = 1 := by
  simp [counts]

example : IsProbabilityMeasure (volume.tilted φ) ∧
    iIndepFun (fun i : Fin 2 => fun r : Fin 2 → ℝ => r i)
      (Measure.pi fun _ : Fin 2 => volume.tilted φ) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  exact ⟨model.1, model.2.1 2⟩

example : ((Measure.pi fun _ : Fin 2 => volume.tilted φ).bind
      (fun r => Measure.pi fun i : Fin 2 => poissonMeasure (Real.exp (r i)).toNNReal))
        {![0, 3]} = ENNReal.ofReal (marginal φ 0) * ENNReal.ofReal (marginal φ 3) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  simpa [Fin.prod_univ_two] using model.2.2.1 2 ![0, 3]

example : HasSum (marginal φ) 1 := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  exact model.2.2.2.1

example : (fun q => φ (grid q)) ∈ concaveSequences 2 ∧
    (fun q : Fin 2 => φ (grid q.succ) - φ (grid q.castSucc)) = ![-1, -3] := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  refine ⟨model.2.2.2.2.1, ?_⟩
  funext q
  fin_cases q <;> norm_num [φ, grid]

example : ![0, -2, 0] ∉ concaveSequences 2 := by
  intro h
  have := h (show (0 : Fin 2) ≤ 1 by decide)
  norm_num at this

example (ψ : Fin 3 → ℝ) : HasSum (gridMarginal grid ψ) 1 ∧
    gridLogLikelihood grid counts ψ =
      2 * Real.log (gridMarginal grid ψ 0) + Real.log (gridMarginal grid ψ 3) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  obtain ⟨hs, hl⟩ := model.2.2.2.2.2.1 ψ
  rw [counts_support] at hl
  exact ⟨hs, by simpa [counts] using hl⟩

example (ψ : Fin 3 → ℝ) : IsMaximumLikelihoodEstimate grid counts ψ ↔
    ψ ∈ concaveSequences 2 ∧ ∀ χ ∈ concaveSequences 2,
      2 * Real.log (gridMarginal grid χ 0) + Real.log (gridMarginal grid χ 3) ≤
        2 * Real.log (gridMarginal grid ψ 0) + Real.log (gridMarginal grid ψ 3) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  have hm := model.2.2.2.2.2.2.1 ψ
  simp only [counts_support] at hm
  simpa [counts] using hm

example (ψ : Fin 3 → ℝ) :
    deriv (fun t => gridLogLikelihood grid counts (Function.update ψ 1 t)) (ψ 1) =
      2 * (Real.exp (-Real.exp (grid 1)) * Real.exp (ψ 1) /
        ∑ q, Real.exp (-Real.exp (grid q)) * Real.exp (ψ q)) +
      Real.exp (3 * grid 1 - Real.exp (grid 1)) / 6 * Real.exp (ψ 1) /
        (∑ q, Real.exp (3 * grid q - Real.exp (grid q)) / 6 * Real.exp (ψ q)) -
      3 * (Real.exp (ψ 1) / ∑ q, Real.exp (ψ q)) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  have hd := (model.2.2.2.2.2.2.2.1 ψ 1).deriv
  simp only [counts_support] at hd
  simpa [counts, show Nat.factorial 3 = 6 by decide,
    show (2 : ℝ) + 1 = 3 by norm_num] using hd

example : ∃ project : (Fin 3 → ℝ) → (Fin 3 → ℝ),
    IsConcaveProjection 2 project ∧
    (∑ q, (project ![0, -2, 0] q - ![0, -2, 0] q) ^ 2) ≤ 4 ∧
    ∃ u y : ℕ → Fin 3 → ℝ,
      IsAcceleratedProximalAscent grid counts project (fun _ => 1) (fun _ => 1 / 2)
        (fun q => φ (grid q)) u y ∧
      (∀ k, u k ∈ concaveSequences 2) ∧
      u 1 = project (fun q => φ (grid q) +
        deriv (fun t => gridLogLikelihood grid counts
          (Function.update (fun q => φ (grid q)) q t)) (φ (grid q))) ∧
      y 1 = fun q => u 1 q + 1 / 2 * (u 1 q - φ (grid q)) := by
  have model := poisson_log_concave_model φ φ_concave φ_integrable 2 grid 0 1
    (by norm_num) (by intro q; simp [grid]) counts
  obtain ⟨project, hp, hu⟩ := model.2.2.2.2.2.2.2.2
  have hzero : (0 : Fin 3 → ℝ) ∈ concaveSequences 2 := by
    intro p q hpq
    simp
  have hbound := (hp ![0, -2, 0]).2 hzero
  have hb : (∑ q, (project ![0, -2, 0] q - ![0, -2, 0] q) ^ 2) ≤ 4 := by
    simpa [Fin.sum_univ_three, show (2 : ℝ) ^ 2 = 4 by norm_num] using hbound
  obtain ⟨u, y, hupdate, hfeasible⟩ := hu (fun _ => 1) (fun _ => 1 / 2)
    (by intro k; norm_num) (by intro k; norm_num)
    (fun q => φ (grid q)) model.2.2.2.2.1
  refine ⟨project, hp, hb, u, y, hupdate, hfeasible, ?_, ?_⟩
  · simpa [hupdate.2.1] using (hupdate.2.2 0).1
  · simpa [hupdate.1] using (hupdate.2.2 0).2

end DomainsTest.Biology.PoissonLogConcave
