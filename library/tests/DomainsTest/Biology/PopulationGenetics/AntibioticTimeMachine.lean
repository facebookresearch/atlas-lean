/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.Basic
import Domains.Biology.PopulationGenetics.AntibioticTimeMachine
import Mathlib.Data.Set.Finite.List

/-!
# Tests for the antibiotic time machine problem

Two drugs on two genotypes: the first spreads the wild type evenly over both genotypes and fixes
the other genotype, and the second swaps the two genotypes. The tests cover the order of the drugs
in a plan, thresholds inside and outside `[0, 1]`, malformed instances and an undecodable
bitstring. Exact optimizers exist, so the statement about them in `timeMachineDecision_npHard` is
not vacuous.
-/

namespace DomainsTest.Biology.PopulationGenetics.AntibioticTimeMachine

open WantedExt.Biology.AntibioticTimeMachineWanted
open MetaMathlibExt.BitstringEncoding Cslib.Complexity

private def drugs : List (List (ℕ × ℕ)) :=
  [[(1, 2), (1, 2), (0, 1), (1, 1)], [(0, 1), (1, 1), (1, 1), (0, 1)]]

private theorem drug_zero (N : ℕ) : drugMatrix (1, N, drugs) 0 = !![1 / 2, 1 / 2; 0, 1] := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    exact Fin.forall_fin_two.mpr (by norm_num [drugMatrix, drugs])

private theorem drug_one (N : ℕ) : drugMatrix (1, N, drugs) 1 = !![0, 1; 1, 0] := by
  refine Matrix.ext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
    exact Fin.forall_fin_two.mpr (by norm_num [drugMatrix, drugs])

private theorem wellFormed (N : ℕ) : WellFormed (1, N, drugs) := by
  refine ⟨by simp [drugs], (by decide : ∀ t ∈ drugs, t.length = (1 + 1) ^ 2 ∧ ∀ p ∈ t, 0 < p.2),
    Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩
  · change drugMatrix (1, N, drugs) 0 ∈ Matrix.rowStochastic ℚ (Fin 2)
    rw [drug_zero, Matrix.mem_rowStochastic_iff_sum]
    norm_num [Fin.forall_fin_two]
  · change drugMatrix (1, N, drugs) 1 ∈ Matrix.rowStochastic ℚ (Fin 2)
    rw [drug_one, Matrix.mem_rowStochastic_iff_sum]
    norm_num [Fin.forall_fin_two]

/-! ### Return probabilities -/

-- The first drug of a plan acts first.
example : returnProbability (1, 2, drugs) [0, 1] = 1 / 2 := by
  simp [returnProbability, drug_zero, drug_one, Matrix.mul_apply]

example : returnProbability (1, 2, drugs) [1, 0] = 0 := by
  simp [returnProbability, drug_zero, drug_one, Matrix.mul_apply]

example : returnProbability (1, 2, drugs) [1, 1] = 1 := by
  simp [returnProbability, drug_one, Matrix.mul_apply]

-- The empty plan leaves the wild type in place.
example : returnProbability (1, 0, drugs) [] = 1 := by simp [returnProbability]

/-! ### The decision problem -/

private theorem accepts_iff (α : ℚ) (i : Instance) : timeMachineDec α (bitEncode i) = true ↔
    WellFormed i ∧ 0 ≤ α ∧ α ≤ 1 ∧ ∃ plan, IsPlan i plan ∧ α ≤ returnProbability i plan := by
  simp [timeMachineDec]

-- Swapping twice returns with probability `1`.
example : timeMachineDec 1 (bitEncode ((1, 2, drugs) : Instance)) = true :=
  (accepts_iff _ _).mpr ⟨wellFormed 2, zero_le_one, le_rfl, [1, 1], by simp [IsPlan, drugs], by
    simp [returnProbability, drug_one, Matrix.mul_apply]⟩

-- With a single drug the best return probability is `1 / 2`.
private theorem le_half {plan : List ℕ} (h : IsPlan (1, 1, drugs) plan) :
    returnProbability (1, 1, drugs) plan ≤ 1 / 2 := by
  obtain ⟨hl, hk⟩ := h
  obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hl
  have : k < 2 := hk k (by simp)
  interval_cases k <;> norm_num [returnProbability, drug_zero, drug_one]

example : timeMachineDec (1 / 2) (bitEncode ((1, 1, drugs) : Instance)) = true :=
  (accepts_iff _ _).mpr ⟨wellFormed 1, by norm_num, by norm_num, [0], by simp [IsPlan, drugs], by
    simp [returnProbability, drug_zero]⟩

example : timeMachineDec 1 (bitEncode ((1, 1, drugs) : Instance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff]
  rintro ⟨-, -, -, plan, hp, h⟩
  have := h.trans (le_half hp)
  norm_num at this

-- Thresholds outside `[0, 1]` are rejected, even those below every return probability.
example (N : ℕ) : timeMachineDec (-1) (bitEncode ((1, N, drugs) : Instance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff]
  rintro ⟨-, h, -⟩
  norm_num at h

example (N : ℕ) : timeMachineDec 2 (bitEncode ((1, N, drugs) : Instance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff]
  rintro ⟨-, -, h, -⟩
  norm_num at h

-- Without drugs the empty plan would return with probability `1`, but the instance is malformed.
example : timeMachineDec 1 (bitEncode ((0, 0, []) : Instance)) = false := by
  rw [Bool.eq_false_iff, ne_eq, accepts_iff]
  exact fun h => h.1.1 rfl

-- So are a matrix with too many entries, a zero denominator and a row that sums to `1 / 2`.
example : ¬WellFormed (0, 1, [[(1, 1), (0, 1)]]) := fun h => by simpa using h.2.1

example : ¬WellFormed (0, 1, [[(1, 0)]]) := fun h => by simpa using h.2.1

example : ¬WellFormed (0, 1, [[(1, 2)]]) := fun h => by
  have := Matrix.sum_row_of_mem_rowStochastic (h.2.2 ⟨0, by simp⟩) 0
  norm_num [drugMatrix] at this

-- The empty bitstring does not decode.
example (α : ℚ) : timeMachineDec α [] = false := rfl

/-! ### NP-hardness -/

example (L : DecisionProblem) (h : PolyManyOneRed (timeMachineDec 1) L) : NPHard L :=
  timeMachineDecision_npHard.1.of_polyManyOneRed h

private theorem exists_isExactOptimizer : ∃ optimum, IsExactOptimizer optimum := by
  have h (i : Instance) : ∃ p, WellFormed i → IsPlan i p ∧
      ∀ q, IsPlan i q → returnProbability i q ≤ returnProbability i p := by
    by_cases hi : WellFormed i
    · have hf : {p | IsPlan i p}.Finite :=
        ((List.finite_length_eq (Fin i.2.2.length) i.2.1).image (List.map Fin.val)).subset
          fun p hp => ⟨p.pmap Fin.mk hp.2, by simpa using hp.1, by simp [List.map_pmap]⟩
      obtain ⟨p, hp, hm⟩ := Set.exists_max_image _ (returnProbability i) hf
        ⟨List.replicate i.2.1 0, by simp, fun k hk => by
          rw [List.eq_of_mem_replicate hk]
          exact List.length_pos_iff.mpr hi.1⟩
      exact ⟨p, fun _ => ⟨hp, hm⟩⟩
    · exact ⟨[], fun h => absurd h hi⟩
  choose p hp using h
  exact ⟨fun i => returnProbability i (p i), fun i hi =>
    ⟨⟨p i, (hp i hi).1, rfl⟩, (hp i hi).2⟩⟩

example : ∃ optimum, IsExactOptimizer optimum ∧ NPHard (exactOptimizerDec optimum) :=
  exists_isExactOptimizer.imp fun o ho => ⟨ho, timeMachineDecision_npHard.2 o ho⟩

end DomainsTest.Biology.PopulationGenetics.AntibioticTimeMachine
