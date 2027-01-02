/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Clustering.BayesianHierarchy

/-! # Tests for posterior agglomeration -/

open Finset Cslib.MachineLearning.Clustering.BayesianHierarchy
open MathlibExt.Probability.Statistics.Bayesian

namespace BayesianHierarchyTest

private abbrev cohort := (univ : Finset (Fin 3))

private def classes : Finpartition cohort :=
  (⊥ : Finpartition cohort).mergeParts {{0}, {1}} (by decide) (by decide)

open scoped Classical in
private noncomputable def model : Model cohort where
  prior _ := 1
  likelihood Q := if Q = classes then 1 else 0
  prior_nonneg _ := zero_le_one
  likelihood_nonneg _ := by split <;> simp
  evidence_pos := by simp [finiteEvidence]

/-- The observed profile selects the partition `01 | 2` under a flat prior. -/
example : model.score {{0}, {1}} = 1 ∧ model.score {{0}, {2}} = 0 := by
  classical
  simp [Model.score, model, finitePosterior, finiteEvidence]
  exact ⟨by decide, by decide⟩

/-- With three samples a rule that first allows one merge then stops leaves two blocks. -/
example : ∃ past P, History model (fun h => 2 ≤ h.length) past P ∧ #P.parts = 2 := by
  obtain ⟨past, P, hr, hend⟩ := exists_stopped model (fun h => 2 ≤ h.length)
  refine ⟨past, P, hr, ?_⟩
  have hc := hr.nested.2
  have hs : #cohort = 3 := by decide
  cases hr with
  | start => simp [hs] at hend
  | merge _ go _ _ => simp only [List.length_cons] at hc go; omega

end BayesianHierarchyTest
