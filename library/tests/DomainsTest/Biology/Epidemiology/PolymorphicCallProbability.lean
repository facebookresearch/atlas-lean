/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PolymorphicCallProbability
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for the allele frequency maximizing polymorphic calls
-/

namespace DomainsTest.Biology.Epidemiology.PolymorphicCallProbability

open Domains.Biology.Epidemiology.PolymorphicCallProbability

-- With two lineages the probability is `1 / 2` at `p = 1 / 2` and `3 / 8` at `p = 1 / 4`.
example : polymorphicCallProbability 2 (1 / 2) = 1 / 2 := by
  norm_num [polymorphicCallProbability]

example : polymorphicCallProbability 2 (1 / 4) = 3 / 8 := by
  norm_num [polymorphicCallProbability]

-- A single lineage never gives a polymorphic call.
example (p : ℝ) : polymorphicCallProbability 1 p = 0 := by
  simp only [polymorphicCallProbability, pow_one]
  ring

-- The theorem with three lineages, at `p = 1 / 4`.
example : polymorphicCallProbability 3 (1 / 4) ≤ polymorphicCallProbability 3 (1 / 2) :=
  isMaxOn_iff.mp (isMaxOn_polymorphicCallProbability 3 (by norm_num)) _ ⟨by norm_num, by norm_num⟩

end DomainsTest.Biology.Epidemiology.PolymorphicCallProbability
