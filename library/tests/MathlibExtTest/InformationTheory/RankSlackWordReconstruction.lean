/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RankSlackWordReconstruction
import Mathlib.Tactic

/-! # Ordered rank relabeling under priced substitutions

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §5.1, received words and substitution distance, pp. 132–134. Vadhan measures received-word disagreement at individual coordinates. The rank slack extension and mask characterization are proved here. -/

open MathlibExt.InformationTheory.RankSlackWordReconstruction
namespace RankSlackWordReconstructionTest
example : legal 2 4 (fun k ↦ k+2) := ⟨fun _ _ h ↦ Nat.add_lt_add_right h 2,by decide⟩
end RankSlackWordReconstructionTest
