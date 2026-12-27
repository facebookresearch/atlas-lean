/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50

/-!
# Consequences of finiteness for four and five arms
-/

namespace MathlibExtTest.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50

open MathlibExt.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50Wanted

example : ∃ b : Fin 4 → ℕ, ∀ ℓ ∈ abelianSpokeTuples 4, ∀ i, ℓ i ≤ b i :=
  (abelianSpokeTuplesFiniteManyArms_holds 4 (by decide)).bddAbove

example : ({ℓ : Fin 5 → ℕ | ℓ ∈ abelianSpokeTuples 5 ∧ 2 ≤ ℓ 0}).Finite :=
  (abelianSpokeTuplesFiniteManyArms_holds 5 (by decide)).subset fun _ h ↦ h.1

end MathlibExtTest.GraphTheory.AbelianSpokeGraphFinitenessAIMOtherProblem50
