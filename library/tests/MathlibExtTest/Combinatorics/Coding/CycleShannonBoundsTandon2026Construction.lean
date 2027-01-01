/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsTandon2026Construction

/-!
# Tests for Tandon's dimension-500 code

The code gives the corresponding lower bound on the Shannon capacity of the seven-cycle, and it
has more than $367^{100}$ words, so its rate exceeds the Polak–Schrijver rate $367^{1/5}$.

Source: Tandon, arXiv:2608.30273, exact dimension-500 construction.
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsTandon2026Construction

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

example :
    ENNReal.rpow (tandon2026Mstar : ENNReal) ((500 : ℝ)⁻¹) ≤ shannonCapacityCycle 7 :=
  tandon2026LowerBound

example : ∃ A : Finset (Fin 500 → ZMod 7), IsCycleCode 7 A ∧ 367 ^ 100 < A.card := by
  obtain ⟨A, hA, hcard⟩ := tandon2026Construction
  exact ⟨A, hA, by rw [hcard]; decide +kernel⟩

end MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsTandon2026Construction
