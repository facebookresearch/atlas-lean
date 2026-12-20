/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.FixedWeightDisjointRectangle
import Mathlib.Tactic.NormNum

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

example (A B : Finset (Finset (Fin 10))) (a : ∀ x ∈ A, x.card = 2)
    (b : ∀ y ∈ B, y.card = 2) (disj : ∀ x ∈ A, ∀ y ∈ B, Disjoint x y) :
    A.card*B.card ≤ 100 := by
  have bound := (fixed_weight_disjoint_rectangle 5 2).1 A B ⟨a,b,disj⟩
  exact bound
