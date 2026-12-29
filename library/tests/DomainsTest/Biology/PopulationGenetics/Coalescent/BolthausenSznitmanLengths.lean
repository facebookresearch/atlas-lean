/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths

/-!
# Tests for the branch lengths of the Bolthausen–Sznitman coalescent

Corollaries of `WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted.`
`tendsto_internalLength_externalLength`: a lower bound for the internal length of large samples,
the internal mutation count at rate `2`, one limit law that serves every mutation rate, and the
fact that this law is not a point mass.
-/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open MathlibExt.Biology.PopulationGenetics.Coalescent.LambdaPartitionCoalescent
open WantedExt.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengthsWanted

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths

/-- For large samples the internal length is at least half of `n / (log n)²`, except on an event
of probability less than `1 / 100`. -/
example : ∀ᶠ n : ℕ in atTop, inputMeasure volume n
    {ω | (internalLength volume n ω).toReal ≤ n / Real.log n ^ 2 / 2} < 1 / 100 := by
  obtain ⟨ν, -, hI, -⟩ := tendsto_internalLength_externalLength 1
  have h1 : (0 : ENNReal) < 1 / 100 := by simp
  filter_upwards [(hI (1 / 2) (by norm_num)).eventually (gt_mem_nhds h1), eventually_ge_atTop 2]
    with n hn hn2
  refine (measure_mono fun ω hω => ?_).trans_lt hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have h2 : Real.log n ^ 2 / n * (internalLength volume n ω).toReal ≤
      Real.log n ^ 2 / n * (n / Real.log n ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hω (by positivity)
  have h3 : Real.log n ^ 2 / n * (n / Real.log n ^ 2 / 2) = 1 / 2 := by field_simp
  change 1 / 2 ≤ |Real.log n ^ 2 / n * (internalLength volume n ω).toReal - 1|
  rw [abs_sub_comm]
  exact le_trans (by linarith) (le_abs_self _)

/-- At mutation rate `2`, the rescaled number of internal mutations is within `1` of `2` with
probability tending to `1`. -/
example : Tendsto (fun n : ℕ => mutationMeasure volume n 2
    {p | 1 ≤ |Real.log n ^ 2 / n * (p.2.1 : ℝ) - 2|}) atTop (𝓝 0) := by
  obtain ⟨ν, -, -, -, hM, -⟩ := tendsto_internalLength_externalLength 2
  simpa using hM 1 one_pos

/-- One law serves the external length and the external mutation counts of every rate. -/
example : ∃ ν : ProbabilityMeasure ℝ,
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.log n ^ 2 / n * (externalLength volume n ω).toReal -
        Real.log n - Real.log (Real.log n))
      atTop (fun z => z - 1) (inputMeasure volume) (ν : Measure ℝ) ∧
    ∀ μ : ℝ≥0, TendstoInDistribution
      (fun (n : ℕ) p => Real.log n ^ 2 / n * (p.2.2 : ℝ) - μ * Real.log n -
        μ * Real.log (Real.log n))
      atTop (fun z => μ * (z - 1)) (fun n => mutationMeasure volume n μ) (ν : Measure ℝ) := by
  obtain ⟨ν, hν, -, hE, -⟩ := tendsto_internalLength_externalLength 1
  refine ⟨ν, hE, fun μ => ?_⟩
  obtain ⟨ν', hν', -, -, -, hM⟩ := tendsto_internalLength_externalLength μ
  have h0 : (ν' : Measure ℝ) = ν :=
    Measure.ext_of_charFun (funext fun θ => (hν' θ).trans (hν θ).symm)
  have h : ν' = ν := Subtype.ext h0
  rwa [h] at hM

/-- The limit law is not a point mass, so the external length keeps random fluctuations. -/
example : ∃ ν : ProbabilityMeasure ℝ, (∀ c : ℝ, (ν : Measure ℝ) ≠ Measure.dirac c) ∧
    TendstoInDistribution
      (fun (n : ℕ) ω => Real.log n ^ 2 / n * (externalLength volume n ω).toReal -
        Real.log n - Real.log (Real.log n))
      atTop (fun z => z - 1) (inputMeasure volume) (ν : Measure ℝ) := by
  obtain ⟨ν, hν, -, hE, -⟩ := tendsto_internalLength_externalLength 1
  refine ⟨ν, fun c hc => ?_, hE⟩
  have h1 := congrArg norm (hν 1)
  rw [hc, charFun_dirac, Complex.norm_exp, Complex.norm_exp] at h1
  have h2 := Real.exp_injective h1
  simp at h2

end DomainsTest.Biology.PopulationGenetics.Coalescent.BolthausenSznitmanLengths
