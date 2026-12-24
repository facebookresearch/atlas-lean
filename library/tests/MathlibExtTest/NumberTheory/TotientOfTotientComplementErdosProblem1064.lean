/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

open Filter
open MathlibExt.NumberTheory.TotientOfTotientComplementErdosProblem1064Wanted

example : ∀ᶠ N in atTop, totientExceedsProportion N ∈ Set.Ioo (3 / 4 : ℝ) (5 / 4) := by
  obtain ⟨hlower, hupper⟩ := tendsto_order.mp totientExceedsAlmostAll_holds
  exact (hlower _ (by norm_num)).and (hupper _ (by norm_num))

example : Nat.totient (5 - Nat.totient 5) < Nat.totient 5 := by decide

example : ¬ Nat.totient (30 - Nat.totient 30) < Nat.totient 30 := by decide
