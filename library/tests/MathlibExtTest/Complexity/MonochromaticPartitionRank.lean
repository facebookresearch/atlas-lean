/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.MonochromaticPartitionRank

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Protocol

-- Even the zero matrix satisfies the general partition bound, with no accepting cells.
example : (commMatrix ℝ (fun (_ _ : Unit) => false)).rank ≤ 0 := by
  simpa using rank_le_accepting_rectangles (I := Unit) (fun (_ _ : Unit) => false)
    (fun _ => Set.univ) (fun _ => Set.univ) (fun _ => false)
    (fun _ _ => ⟨(), by simp, by simp⟩) (by simp)
