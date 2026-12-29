/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.WalkPathReversalEvidence
import Mathlib.Tactic

/-! # Path evidence for time reversal

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.4.2, Definition 2.48 and transition matrices, pp. 35–36. Vadhan defines finite graph walks and row evolution. The path likelihood identity and its stationary information rate are derived here. -/

open MathlibExt.Probability.WalkPathReversalEvidence
namespace WalkPathReversalEvidenceTest
-- Clockwise transitions on three states are twice as heavy as counterclockwise ones.
-- A closed clockwise triangle has an eightfold forward/reverse likelihood ratio.
private noncomputable def P (i j : Fin 3) : ℝ := if j=i+1 then 1/2 else 1/4
private noncomputable def μ (_ : Fin 3) : ℝ := 1/3
example : μ 0*(factors P μ 0 [1,2,0]).1 = 8*(factors P μ 0 [1,2,0]).2 := by
  norm_num [μ,factors,P]
end WalkPathReversalEvidenceTest
