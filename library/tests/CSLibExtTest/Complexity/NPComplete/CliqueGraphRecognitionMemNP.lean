/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.CliqueGraphRecognitionMemNP

namespace MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition

example : cliqueGraphRecognitionDec ∈ Cslib.Complexity.NP := cliqueGraphRecognition_mem_NP

-- Even an empty root has a maximal clique, so a graph with no vertices fails.
example : ¬ CliqueGraphRecognitionFeasible (0, []) := by
  intro h
  obtain ⟨w, hw, _⟩ := complete (by unfold WellFormed; simp) h
  exact Nat.not_lt_zero 0 (hw.2.1 0 hw.1)

-- The same one-row certificate works with arbitrarily many isolated vertices.
example (n : ℕ) : CliqueGraphRecognitionFeasible (n + 2, [(0, 1)]) := by
  apply sound (w := ([0, 1], [[0, 1]]))
  simp [valid, triples, two]

-- Three edge rows cover the triangle, but they have no common point.
example : ¬ triples [0, 1, 2] [[0, 1], [1, 2], [2, 0]] := by
  intro h
  obtain ⟨d, _, hd⟩ := h 0 (by simp) 1 (by simp) 2 (by simp)
  have h₁ := hd [0, 1] (by simp) (by simp [two])
  have h₂ := hd [1, 2] (by simp) (by simp [two])
  have h₃ := hd [2, 0] (by simp) (by simp [two])
  simp at h₁ h₂ h₃
  omega

end MetaMathlibExt.Complexity.NPComplete.CliqueGraphRecognition
