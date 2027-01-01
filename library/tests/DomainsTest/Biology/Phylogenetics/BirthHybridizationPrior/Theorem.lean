/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.BirthHybridizationPrior.Theorem

/-!
# Tests for the birth–hybridization prior on species networks

The prior with uniform inheritance weights, the lineage count without hybridization, and the
transition rates of the lineage count.
-/

namespace DomainsTest.Biology.Phylogenetics.BirthHybridizationPrior.Theorem

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.BirthHybridizationPriorWanted

/-- The uniform law on `(0, 1)`. -/
private noncomputable def uniform : Measure ℝ := volume.restrict (Set.Ioo 0 1)

private instance instIsProbabilityMeasureUniform : IsProbabilityMeasure uniform :=
  ⟨by simp [uniform]⟩

private lemma uniform_Icc : uniform (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [uniform, Measure.restrict_apply measurableSet_Icc, Set.inter_eq_self_of_subset_right
    Set.Ioo_subset_Icc_self]
  simp

/-- With split and merge rate `1` and uniform inheritance weights, the network of age `1` is almost
surely a species network, and it has parallel branches with positive probability. -/
example : ∃ P : ProbabilityMeasure History, HasJumpLaws (P : Measure History) 1 1 uniform ∧
    (∀ᵐ ω ∂(P : Measure History), IsSpeciesNetwork 1 (networkAt 1 ω)) ∧
    0 < Measure.map (networkAt 1) (P : Measure History) {G | HasParallelBranches G} := by
  obtain ⟨-, P, h1, -, -, -, -, h2, f, hf, -, -, h3⟩ := exists_birth_hybridization_prior 1 1 1
    one_pos zero_le_one one_pos uniform uniform_Icc
  exact ⟨P, h1, h2.mono fun ω h => h.1, hf ▸ (h3 one_pos).2⟩

/-- Without hybridization, any history law with split rate `2` has one lineage at time `3` with
probability `exp (-6)`. -/
example (P : ProbabilityMeasure History) (hP : HasJumpLaws (P : Measure History) 2 0 uniform) :
    (P : Measure History).real {ω | lineageCount ω 3 = 1} = Real.exp (-6) := by
  obtain ⟨-, Q, -, hQ, -, -, -, -, f, -, -, h, -⟩ := exists_birth_hybridization_prior 2 0 1
    two_pos le_rfl one_pos uniform uniform_Icc
  rw [hQ P hP]
  have h1 := (h rfl).2 3 1 le_rfl
  norm_num at h1
  exact h1

/-- From three lineages, with split rate `2` and merge rate `5`: `3 * 2` up, `3 * 5` down. -/
example : countGenerator 2 5 3 4 = 6 ∧ countGenerator 2 5 3 2 = 15 ∧
    countGenerator 2 5 3 3 = -21 ∧ countGenerator 2 5 3 1 = 0 := by
  norm_num [countGenerator, totalRate, Nat.choose]

end DomainsTest.Biology.Phylogenetics.BirthHybridizationPrior.Theorem
