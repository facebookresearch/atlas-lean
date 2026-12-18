/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.StatisticalGenetics.InvalidInstrumentIdentification
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for identification with some invalid instruments

The five-instrument example uses a non-identity diagonal moment matrix and nonconstant
first-stage effects to exercise moment reduction, majority uniqueness, candidate
consistency, and equivalent coefficient/vector identification through
`WantedExt.Biology.InvalidInstrumentIdentificationWanted.identification_iff_consistent`.
The four-instrument example has two conflicting candidate ratios and is not identifiable.

## References

H. Kang, A. Zhang, T. T. Cai and D. S. Small,
"Instrumental Variables Estimation With Some Invalid Instruments and its
Application to Mendelian Randomization", JASA 111 (2016), 132–144,
https://doi.org/10.1080/01621459.2014.994705.
-/

namespace DomainsTest.Biology.InvalidInstrumentIdentification

open WantedExt.Biology.InvalidInstrumentIdentificationWanted
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization

private def effects (j : Fin 5) : ℝ := if j = 4 then 1 else 0

private def firstStage (j : Fin 5) : ℝ := (j.val : ℝ) + 1

private def momentMatrix : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.diagonal (fun j => (j.val : ℝ) + 2)

private def outcomes (j : Fin 5) : ℝ := effects j + firstStage j * 2

private def exposureMoments (j : Fin 5) : ℝ := ((j.val : ℝ) + 2) * firstStage j

private def outcomeMoments (j : Fin 5) : ℝ := ((j.val : ℝ) + 2) * outcomes j

private theorem momentMatrix_det : momentMatrix.det ≠ 0 := by
  norm_num [momentMatrix, Matrix.det_diagonal, Fin.prod_univ_succ]

private theorem firstStage_nonzero : ∀ j, firstStage j ≠ 0 := by
  intro j
  fin_cases j <;> norm_num [firstStage]

private theorem first_stage_moments : momentMatrix.mulVec firstStage = exposureMoments := by
  funext j
  simp [momentMatrix, Matrix.mulVec_diagonal, exposureMoments]

private theorem momentMatrix_inverse :
    momentMatrix⁻¹ = Matrix.diagonal (fun j : Fin 5 => ((j.val : ℝ) + 2)⁻¹) := by
  apply Matrix.inv_eq_left_inv
  rw [momentMatrix, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.diagonal]

private theorem reduced_moments : momentMatrix⁻¹.mulVec outcomeMoments = outcomes := by
  rw [momentMatrix_inverse]
  funext j
  rw [Matrix.mulVec_diagonal]
  fin_cases j <;> norm_num [outcomeMoments, outcomes, effects, firstStage]

private theorem instrument_ratios (j : Fin 5) :
    ratioEstimate firstStage (momentMatrix⁻¹.mulVec outcomeMoments) j =
      if j = 4 then 11 / 5 else 2 := by
  rw [reduced_moments]
  fin_cases j <;> norm_num [ratioEstimate, outcomes, effects, firstStage]

private theorem effects_sparse : (Function.support effects).ncard < 2 := by
  have h : Function.support effects = ({4} : Set (Fin 5)) := by
    ext j
    simp [Function.mem_support, effects]
  rw [h]
  norm_num

private theorem moments :
    outcomeMoments - momentMatrix.mulVec effects - (2 : ℝ) • exposureMoments = 0 := by
  funext j
  fin_cases j <;>
    norm_num [momentMatrix, Matrix.mulVec_diagonal, outcomeMoments, exposureMoments,
      outcomes, effects, firstStage]

private theorem majority_unique :
    ∃! θ : (Fin 5 → ℝ) × ℝ, Admissible firstStage outcomes 2 θ := by
  have h := identification_iff_consistent momentMatrix exposureMoments outcomeMoments
    firstStage effects 2 2 momentMatrix_det first_stage_moments firstStage_nonzero
    (by norm_num) (by norm_num) moments effects_sparse
  simpa only [reduced_moments] using h.2.2.1 (by norm_num)

private theorem moment_reduction (a : Fin 5 → ℝ) (b : ℝ) :
    outcomeMoments - momentMatrix.mulVec a - b • exposureMoments = 0 ↔
      ∀ j, outcomes j = a j + firstStage j * b := by
  have h := identification_iff_consistent momentMatrix exposureMoments outcomeMoments
    firstStage effects 2 2 momentMatrix_det first_stage_moments firstStage_nonzero
    (by norm_num) (by norm_num) moments effects_sparse
  simpa only [reduced_moments] using h.1 a b

private theorem majority_consistent (C C' : Finset (Fin 5)) (q q' : ℝ)
    (hC : Candidate firstStage outcomes 2 C q)
    (hC' : Candidate firstStage outcomes 2 C' q') : q = q' := by
  have h := identification_iff_consistent momentMatrix exposureMoments outcomeMoments
    firstStage effects 2 2 momentMatrix_det first_stage_moments firstStage_nonzero
    (by norm_num) (by norm_num) moments effects_sparse
  have hc : (∃! θ, Admissible firstStage outcomes 2 θ) ↔
      ∀ (C C' : Finset (Fin 5)) (q q' : ℝ),
        Candidate firstStage outcomes 2 C q →
          Candidate firstStage outcomes 2 C' q' → q = q' := by
    simpa only [reduced_moments] using h.2.1
  exact hc.mp majority_unique C C' q q' hC hC'

private theorem equivalent_identification :
    (∀ θ : (Fin 5 → ℝ) × ℝ, Admissible firstStage outcomes 2 θ → θ.2 = 2) ↔
      ∀ θ : (Fin 5 → ℝ) × ℝ, Admissible firstStage outcomes 2 θ → θ.1 = effects := by
  have h := identification_iff_consistent momentMatrix exposureMoments outcomeMoments
    firstStage effects 2 2 momentMatrix_det first_stage_moments firstStage_nonzero
    (by norm_num) (by norm_num) moments effects_sparse
  simpa only [reduced_moments] using h.2.2.2

private theorem consistency_identifies (θ : (Fin 5 → ℝ) × ℝ)
    (hθ : Admissible firstStage outcomes 2 θ) : θ = (effects, 2) := by
  have h := identification_iff_consistent momentMatrix exposureMoments outcomeMoments
    firstStage effects 2 2 momentMatrix_det first_stage_moments firstStage_nonzero
    (by norm_num) (by norm_num) moments effects_sparse
  have hu : ∃! θ, Admissible firstStage outcomes 2 θ := by
    simpa only [reduced_moments] using
      h.2.1.mpr (by simpa only [reduced_moments] using majority_consistent)
  have hsol : Admissible firstStage outcomes 2 (effects, 2) := by
    exact ⟨fun j => by simp [outcomes], effects_sparse⟩
  exact hu.unique hθ hsol

private theorem direct_effects_identified :
    ∀ θ : (Fin 5 → ℝ) × ℝ, Admissible firstStage outcomes 2 θ → θ.1 = effects := by
  apply equivalent_identification.mp
  intro θ hθ
  exact congrArg Prod.snd (consistency_identifies θ hθ)

private theorem coefficient_identified :
    ∀ θ : (Fin 5 → ℝ) × ℝ, Admissible firstStage outcomes 2 θ → θ.2 = 2 :=
  equivalent_identification.mpr direct_effects_identified

private def splitEffects (j : Fin 4) : ℝ := if j < 2 then 0 else 1

private def splitOutcomes (j : Fin 4) : ℝ := if j < 2 then 2 else 3

private theorem conflicting_candidates :
    ¬ ∃! θ : (Fin 4 → ℝ) × ℝ, Admissible (fun _ => 1) splitOutcomes 3 θ := by
  have hs : (Function.support splitEffects).ncard < 3 := by
    have h : Function.support splitEffects = ({2, 3} : Finset (Fin 4)) := by
      ext j
      fin_cases j <;> norm_num [Function.mem_support, splitEffects]
    rw [h, Set.ncard_coe_finset]
    norm_num
  have hm : splitOutcomes - (1 : Matrix (Fin 4) (Fin 4) ℝ).mulVec splitEffects -
      (2 : ℝ) • (fun _ : Fin 4 => (1 : ℝ)) = 0 := by
    funext j
    fin_cases j <;> norm_num [splitOutcomes, splitEffects, Matrix.one_mulVec]
  have h := identification_iff_consistent (1 : Matrix (Fin 4) (Fin 4) ℝ)
    (fun _ => 1) splitOutcomes (fun _ => 1) splitEffects 2 3
    (by simp) (by simp) (by simp) (by norm_num) (by norm_num) hm hs
  have hC : Candidate (fun _ => 1) splitOutcomes 3 {0, 1} 2 := by
    constructor
    · norm_num
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> norm_num [ratioEstimate, splitOutcomes]
  have hC' : Candidate (fun _ => 1) splitOutcomes 3 {2, 3} 3 := by
    constructor
    · norm_num
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl <;> norm_num [ratioEstimate, splitOutcomes]
  intro hu
  have hu' : ∃! θ, Admissible (fun _ => 1)
      ((1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹.mulVec splitOutcomes) 3 θ := by
    simpa using hu
  have heq := h.2.1.mp hu' {0, 1} {2, 3} 2 3 (by simpa using hC) (by simpa using hC')
  norm_num at heq

end DomainsTest.Biology.InvalidInstrumentIdentification
