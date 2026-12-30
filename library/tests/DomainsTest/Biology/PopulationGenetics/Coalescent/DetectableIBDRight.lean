/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.DetectableIBDRight

/-! # Right-sided marginal, sign and sample-block tests -/

public section

open MeasureTheory Filter ProbabilityTheory.FiniteFamily
open MathlibExt.Biology.PopulationGenetics.Coalescent
open Domains.Biology.PopulationGenetics.Coalescent.DetectableIBD

namespace DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBDRight

-- No assumed marginal: integrate under the actual four-leaf marked-tree probability law.
example (s : LineagePair 4) : (∫ u, hit .right 1 1 s u ∂law 4) = 1 / 3 := by
  rw [integral_hit_right s one_pos one_pos]; norm_num

/-- At unit haploid population scale and threshold one Morgan, the four-leaf sign fails. -/
public theorem four_leaf_sign_test : ¬ ConditionalSign (law 4) (hit .right 1 1) := by
  have h := not_conditionalSign_right (Function.Embedding.refl (Fin 4)) (N := 1) (w := 1)
    (by decide) one_pos one_pos (by norm_num)
  simpa [liftPair] using h

-- Treat two diploid individuals as four population gene copies, not as two: 1/9, not 1/5.
example (s : LineagePair 3) : (∫ u, hit .right (2 * 2) 1 s u ∂law 3) = 1 / 9 := by
  rw [integral_hit_right s (by norm_num) one_pos]; norm_num

-- The same four-leaf block evaluated on a common eight-leaf outcome, not an independent copy.
example : ¬ ConditionalSign (law 8)
    (fun s : LineagePair 4 => hit .right 1 1 (blockPair (ℓ := 2) 1 s)) := by
  exact not_conditionalSign_right (blockEmbedding (n := 4) (ℓ := 2) 1)
    (by decide) one_pos one_pos (by norm_num)

-- With five leaves the sign also fails at `N * w = 1 / 100`, far below the bound `1 / (5 - 1)`.
example : ¬ ConditionalSign (law 5) (hit .right 1 (1 / 100)) := by
  have h := not_conditionalSign_right_of_five_le (Function.Embedding.refl (Fin 5)) (N := 1)
    (w := 1 / 100) le_rfl one_pos (by norm_num)
  simpa [liftPair] using h

-- The same for a block of five leaves of a common ten-leaf outcome.
example : ¬ ConditionalSign (law 10)
    (fun s : LineagePair 5 => hit .right 1 (1 / 100) (blockPair (ℓ := 2) 1 s)) :=
  not_conditionalSign_right_of_five_le (blockEmbedding (n := 5) (ℓ := 2) 1) le_rfl one_pos
    (by norm_num)

end DomainsTest.Biology.PopulationGenetics.Coalescent.DetectableIBDRight
