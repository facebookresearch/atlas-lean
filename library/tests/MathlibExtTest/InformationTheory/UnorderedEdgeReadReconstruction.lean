/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.UnorderedEdgeReadReconstruction
import Mathlib.Tactic

/-! # Reconstruction from unordered edge reports

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1.1, Definition 5.2 and Proposition 5.5, pp. 133–134. Vadhan explains uniqueness through disjoint observations for ordinary substitutions. These lossless but unordered local reports form a different deterministic channel. -/

open MathlibExt.InformationTheory.UnorderedEdgeReadReconstruction
namespace UnorderedEdgeReadReconstructionTest
-- With a single unoriented two-site read, the two distinct endpoint assignments
-- survive, but changing only one endpoint would not give a compatible assignment.
private def E (i j : Bool) := i ≠ j
example : agrees E id (!·) ∧ ¬agrees E id (fun _ ↦ false) := by
  constructor
  · intro i j h; cases i <;> cases j <;> simp_all [E]
  · intro h; have z := h false true (by simp [E]); simp at z
end UnorderedEdgeReadReconstructionTest
