/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneWaySubspaceGraphs
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Matrix

example : ¬∃ (s : Matrix (Fin 3) (Fin 2) (ZMod 2) → Fin 5 → Bool)
    (r : (Fin 5 → Bool) → (Fin 2 → ZMod 2) → (Fin 3 → ZMod 2) → Bool),
    ∀ M x y, r (s M) x y = decide (M.mulVec x = y) := by
  rw [one_way_subspace_graphs]; decide
