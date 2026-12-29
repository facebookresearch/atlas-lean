/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.PerfectMatchingSimple
import Mathlib.Data.Fintype.Fin

/-!
# Tests for simple multigraphs among perfect matchings

Four half-edges at two vertices: two loops, or a double edge. Four half-edges at three vertices: a
path.
-/

namespace PerfectMatchingSimpleTest

open Finset WantedExt.Biology.Epidemiology.ConfigurationModelSIRWanted

/-- The matching with pairs `{0, 1}` and `{2, 3}`. -/
def σ : Pairing (Fin 4) := ⟨Equiv.swap 0 1 * Equiv.swap 2 3, by decide⟩

/-- Half-edges `0, 1` at vertex `0` and `2, 3` at vertex `1`: two loops. -/
example : ¬ SimplePairing (![0, 0, 1, 1] : Fin 4 → Fin 2) σ := by
  unfold SimplePairing; decide

/-- Half-edges `0, 2` at vertex `0` and `1, 3` at vertex `1`: a double edge, but no loop. -/
example : (∀ h, (![0, 1, 0, 1] : Fin 4 → Fin 2) h ≠ (![0, 1, 0, 1] : Fin 4 → Fin 2) (σ.1 h)) ∧
    ¬ SimplePairing (![0, 1, 0, 1] : Fin 4 → Fin 2) σ := by
  constructor
  · decide
  · unfold SimplePairing; decide

/-- Half-edges `0, 2` at vertex `0`, `1` at vertex `1` and `3` at vertex `2`: a path. -/
example : SimplePairing (![0, 1, 0, 2] : Fin 4 → Fin 3) σ := by
  unfold SimplePairing; decide

/-- The pairs at a common vertex include the diagonal: `4 + 2` pairs for the path. -/
example : #(samePairs (![0, 1, 0, 2] : Fin 4 → Fin 3) univ) = 6 := by decide

end PerfectMatchingSimpleTest
