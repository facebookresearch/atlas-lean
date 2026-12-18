/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum

/-! # Regression checks for the X-chromosomal equivalence test of Hardy–Weinberg equilibrium

At the female genotype probabilities `π = (1/4, 1/2, 1/4)` and `pY = 1/2` the SNP is in
Hardy–Weinberg equilibrium on the X chromosome, so both components and the distance vanish; with
`lam = 1/2` the asymptotic variances are `σ_f² = 8` and `σ_m² = 12`. A sample of `4` females with
genotype counts `(1, 2, 1)` and `2` males with one `A` allele has `Δ̂ = 0` and `τ̂ = 0`, and every
test with a positive margin rejects there. At `π = (1/3, 1/3, 1/3)` and `pY = 1/2` the female
component is `-log 2`, so `Δ ≥ log 2` lies above the margin `√2 log 1.4`, and with balanced
samples the rejection probability tends to `0`: the hypotheses of the asymptotic statements can
be met. -/

namespace DomainsTest.Biology.PopulationGenetics.XChromosomalHWE

open Filter Topology Domains.Biology.PopulationGenetics.XChromosomalHWE
  Domains.Biology.PopulationGenetics.XChromosomalHWEAsymptotics

private noncomputable def hwePi : Fin 3 → ℝ := ![1 / 4, 1 / 2, 1 / 4]

private noncomputable def flatPi : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]

private theorem hwePi_pos : ∀ j, 0 < hwePi j := by
  intro j
  fin_cases j <;> norm_num [hwePi]

private theorem hwePi_sum : ∑ j, hwePi j = 1 := by
  norm_num [hwePi, Fin.sum_univ_three]

private theorem flatPi_pos : ∀ j, 0 < flatPi j := by
  intro j
  fin_cases j <;> norm_num [flatPi]

private theorem flatPi_sum : ∑ j, flatPi j = 1 := by
  norm_num [flatPi, Fin.sum_univ_three]

/-- `π = (1/4, 1/2, 1/4)` and `pY = 1/2` are in Hardy–Weinberg equilibrium on the X chromosome. -/
example : IsXHWE hwePi (1 / 2) := by
  norm_num [IsXHWE, hwePi, femaleAlleleFreq]

/-- At `π = (1/4, 1/2, 1/4)` and `pY = 1/2` the distance vanishes. -/
example : diseqDist hwePi (1 / 2) = 0 :=
  (diseqDist_eq_zero_iff hwePi_pos hwePi_sum (by norm_num) (by norm_num)).2
    (by norm_num [IsXHWE, hwePi, femaleAlleleFreq])

/-- The female component of `π = (1/3, 1/3, 1/3)` is `-log 2`. -/
example : femaleDiseq flatPi = -Real.log 2 := by
  simp only [femaleDiseq, flatPi, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The female deviation from Hardy–Weinberg proportions of `π = (1/3, 1/3, 1/3)` is `1/12`. -/
example : MathlibExt.Biology.PopulationGenetics.HardyWeinberg.hwDeviation
    (femaleGenotypeLaw flatPi (fun j => (flatPi_pos j).le) flatPi_sum) = 1 / 12 := by
  rw [(hwDeviation_femaleGenotypeLaw (fun j => (flatPi_pos j).le) flatPi_sum).2]
  norm_num [flatPi]

/-- At `π = (1/4, 1/2, 1/4)` and `lam = 1/2`, `σ_f² = 8`. -/
example : femaleVar hwePi (1 / 2) = 8 := by
  norm_num [femaleVar, hwePi]

/-- At `π = (1/4, 1/2, 1/4)`, `pY = 1/2` and `lam = 1/2`, `σ_m² = 12`. -/
example : sexVar hwePi (1 / 2) (1 / 2) = 12 := by
  norm_num [sexVar, femaleAlleleFreq, hwePi]

/-- Genotype counts `(1, 2, 1)` of `4` females and one `A` allele among `2` males: the test with
margin `ε = 0.48` and `z = 1.645` rejects, as `Δ̂ = 0` and `τ̂ = 0`. -/
example : Rejects 0.48 1.645 4 2 ![1, 2, 1] 1 := by
  have hfreq : freqHat 4 ![1, 2, 1] = hwePi := by
    funext j
    fin_cases j <;> norm_num [freqHat, hwePi]
  have hY : freqYHat 2 1 = 1 / 2 := by norm_num [freqYHat]
  have hhwe : IsXHWE hwePi (1 / 2) := by
    norm_num [IsXHWE, hwePi, femaleAlleleFreq]
  have hp₀ : 0 < femaleAlleleFreq hwePi := by norm_num [femaleAlleleFreq, hwePi]
  have hp₁ : femaleAlleleFreq hwePi < 1 := by norm_num [femaleAlleleFreq, hwePi]
  have hf : femaleDiseq hwePi = 0 := (femaleDiseq_eq_zero_iff hwePi_pos hwePi_sum).2.2 hhwe.1
  have hm : sexDiseq hwePi (1 / 2) = 0 :=
    (sexDiseq_eq_zero_iff hp₀ hp₁ (by norm_num) (by norm_num)).2 hhwe.2
  simp only [Rejects, distHat, distVarHat, hfreq, hY, distVar, diseqDist, hf, hm]
  norm_num

/-- The distance at `π = (1/3, 1/3, 1/3)` and `pY = 1/2` lies above the margin `√2 log 1.4`. -/
private theorem margin_lt_flat : margin < diseqDist flatPi (1 / 2) := by
  have hf : femaleDiseq flatPi = -Real.log 2 := by
    simp only [femaleDiseq, flatPi, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring
  have hlog : Real.log 2 ≤ diseqDist flatPi (1 / 2) := by
    rw [diseqDist, hf]
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith [sq_nonneg (sexDiseq flatPi (1 / 2))]
  have hm := abs_margin_sub_lt
  rw [abs_lt] at hm
  linarith [Real.log_two_gt_d9]

/-- Balanced samples, `n₁ k = n₂ k = k`: at `π = (1/3, 1/3, 1/3)` and `pY = 1/2`, where
`Δ > √2 log 1.4`, the probability that the test with that margin rejects tends to `0`, for every
critical value `z`. -/
example (z : ℝ) : Tendsto (fun k => (sampleLaw k k flatPi (fun j => (flatPi_pos j).le) flatPi_sum
    ⟨1 / 2, by norm_num, by norm_num⟩).real {x | Rejects margin z k k x.1 x.2}) atTop (𝓝 0) := by
  have hN : Tendsto (fun k : ℕ => k + k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_right k k) tendsto_id
  have hlam : Tendsto (fun k : ℕ => (k : ℝ) / (k + k)) atTop (𝓝 (1 / 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with k hk
    have : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp
    ring
  have hε : 0 < margin := by
    have hm := abs_margin_sub_lt
    rw [abs_lt] at hm
    linarith
  exact tendsto_rejects_of_margin_lt flatPi_pos flatPi_sum (pY := ⟨1 / 2, by norm_num, by norm_num⟩)
    (by norm_num) (by norm_num) (lam := 1 / 2) (by norm_num) (by norm_num) hN hlam hε
    margin_lt_flat z

end DomainsTest.Biology.PopulationGenetics.XChromosomalHWE
