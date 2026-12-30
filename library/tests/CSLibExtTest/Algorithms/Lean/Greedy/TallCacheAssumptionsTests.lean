/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Greedy.TallCacheAssumptions
import Mathlib.Tactic.NormNum

/-! # Boundary cases for the tall-cache assumptions -/

namespace Cslib.Algorithms.Lean.IdealCache.Tests

open OfflineCaching

private def partialLine : Config := ⟨3, 2, by decide, by decide⟩

-- The budget is exactly 3/2 lines at this threshold, though only one whole line fits.
example : tallCacheAssumptions.{0}.val.admissible 1 (3 / 4) partialLine ∧
    partialLine.lineCapacity = 1 := by
  rw [tallCacheAssumptions.property.2.1]
  norm_num [partialLine, Config.lineCapacity]

-- Increasing the strength to 2 with the same constant would require six words.
example : ¬ tallCacheAssumptions.{0}.val.admissible 2 (3 / 4) partialLine := by
  rw [tallCacheAssumptions.property.2.1]
  norm_num [partialLine]

-- An empty trace incurs no misses on every admissible configuration.
example : tallCacheAssumptions.val.analyzes (fun _ : Unit => []) (fun _ _ q => q = 0) 1 1 := by
  rw [tallCacheAssumptions.property.2.2.2]
  exact ⟨zero_lt_one, zero_lt_one, fun C _ _ => by
    simp [Config.cacheMisses, Config.run, Config.lineRequests, furthestInFuture_nil, misses]⟩

-- Even a vacuous specification does not admit a zero constant.
example : ¬ tallCacheAssumptions.val.analyzes (fun _ : Empty => []) (fun _ _ _ => True) 1 0 := by
  rw [tallCacheAssumptions.property.2.2.2]
  simp

end Cslib.Algorithms.Lean.IdealCache.Tests
