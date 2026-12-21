/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OneWayComparisonRadius
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset

example : ¬∃ (s : Fin 16 → Fin 3) (g : Fin 3 → Fin 16 → Bool), ∀ x : Fin 16,
    (univ.filter fun y : Fin 16 => decide (y<x) ≠ g (s x) y).card ≤ 2 := by
  intro h; have := (one_way_comparison_radius 16 3 2).mp h; omega
example := (one_way_comparison_radius 15 3 2).mpr (by decide)
