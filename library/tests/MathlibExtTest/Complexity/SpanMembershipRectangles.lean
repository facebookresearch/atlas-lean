/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SpanMembershipRectangles

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Module Submodule

-- If the row span already has full column dimension, there is at most one column.
example {n h : ℕ} (A : Finset (Fin n → ZMod 2)) (B : Finset (Submodule (ZMod 2) (Fin n → ZMod 2)))
    (dim : ∀ V ∈ B, finrank (ZMod 2) V = h) (one : ∀ x ∈ A, ∀ V ∈ B, x ∈ V)
    (full : finrank (ZMod 2) (span (ZMod 2) (A : Set (Fin n → ZMod 2))) = h) : B.card ≤ 1 := by
  simpa [full] using (span_membership_rectangle A B dim one).2
