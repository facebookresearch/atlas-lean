/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PartitionCongruences.EtaAverage

/-!
# The first extraction from the constant function
-/

open MathlibExt.PartitionCongruences PowerSeries

example (S : Subring ℂ) : Principal S 11 2 5 (average 11 1 1) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  have h := twists.2.2.principal 1 (Pole.one (S := S))
  norm_num at h
  exact h

example : constantCoeff (transform 7 1 1) = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  exact twists.2.1.zero (Pole.one (S := ⊤)) (.inr (by decide))
