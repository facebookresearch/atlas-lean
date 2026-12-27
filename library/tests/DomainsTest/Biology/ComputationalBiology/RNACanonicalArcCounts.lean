/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.RNACanonicalArcCounts
import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! # Boundary tests for canonical arc counts -/

namespace DomainsTest.Biology.ComputationalBiology.RNACanonicalArcCounts

open Domains.Biology.ComputationalBiology.RNASecondaryStructureAsymptotics
open Domains.Biology.ComputationalBiology.RNAEndpointDistance (StackBound)
open Cslib.Bioinformatics.RNA.PartitionFunction

-- The inner arc has length two. The two arcs form a single stack.
example : {(0, 4), (1, 3)} ∈ canonicalStructs 2 2 5 := by
  rw [mem_canonicalStructs, structs, mem_structures, StackBound]
  decide

example : {(0, 4), (1, 3)} ∉ canonicalStructs 3 2 5 := by
  rw [mem_canonicalStructs, structs, mem_structures, StackBound]
  decide

-- A gap breaks the run even though the arcs are nested.
example : {(0, 5), (2, 3)} ∉ canonicalStructs 1 2 6 := by
  rw [mem_canonicalStructs, structs, mem_structures, StackBound]
  decide

example : canonicalArcCount 4 3 0 0 = 1 := canonicalArcCount_zero _ _ _

example : canonicalArcCount 1 2 6 1 = 0 := by
  by_contra h
  have := (canonicalArcCount_support h).2
  omega

example : canonicalArcCount 1 1 7 4 = 0 := canonicalArcCount_eq_zero (by decide)

example : ∑ l ∈ Finset.range 3, canonicalArcCount 2 1 4 l = 4 := by
  rw [sum_canonicalArcCount_one 2 4]
  decide +kernel

example (y : ℝ) : PowerSeries.coeff 0 (canonicalArcSeries 4 3 y) = 1 := by
  rw [coeff_canonicalArcSeries]
  simp [canonicalArcCount_zero]

example : canonicalArcFrequency 4 3 0 0 = 1 := by
  simpa using sum_canonicalArcFrequency 4 3 0

end DomainsTest.Biology.ComputationalBiology.RNACanonicalArcCounts
