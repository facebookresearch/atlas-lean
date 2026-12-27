/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.ErdosRado

/-! # Tests for the Erdős–Rado theorem -/

open Cardinal Order
open MathlibExt.SetTheory.InfinitaryCombinatoricsWanted

-- The base case gives the singleton arrow at the first uncountable cardinal.
example : MetaMathlibExt.PartitionRelation (succ (ℵ₀ : Cardinal.{0})) 1 ℵ₀
    (fun _ ↦ succ ℵ₀) :=
  partitionRelation_erdosRado le_rfl (n := 1) (by decide)

-- The pair case supplies a full-sized homogeneous set for an arbitrary countable coloring.
example (c : {s : Set (succ ((2 : Cardinal.{0}) ^ ℵ₀)).ord.ToType // #s = 2} →
    (ℵ₀ : Cardinal.{0}).ord.ToType) :
    ∃ (a : (ℵ₀ : Cardinal.{0}).ord.ToType)
      (H : Set (succ ((2 : Cardinal.{0}) ^ ℵ₀)).ord.ToType),
      #H = succ ℵ₀ ∧ ∀ s, s.val ⊆ H → c s = a :=
  (partitionRelation_erdosRado le_rfl (n := 2) (by decide)).2.2 c

-- The triple case uses two cardinal exponentiations in a higher universe.
example : MetaMathlibExt.PartitionRelation (succ ((2 : Cardinal.{1}) ^ ((2 : Cardinal.{1}) ^ ℵ₀)))
    3 ℵ₀ (fun _ ↦ succ ℵ₀) :=
  partitionRelation_erdosRado le_rfl (n := 3) (by decide)
