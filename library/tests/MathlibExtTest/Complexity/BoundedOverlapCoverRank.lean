/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BoundedOverlapCoverRank
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Classical in
example {X Y : Type*} [Fintype Y] (f : X → Y → Bool) (A : Fin 4 → Set X) (B : Fin 4 → Set Y)
    (covers : ∀ x y, f x y = true ↔ ∃ i, x ∈ A i ∧ y ∈ B i)
    (overlap : ∀ x y, (univ.filter fun i => x ∈ A i ∧ y ∈ B i).card ≤ 2) :
    (Protocol.commMatrix ℝ f).rank ≤ 10 := by
  apply (bounded_overlap_cover_rank f A B covers overlap).trans
  decide
