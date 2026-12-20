/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.LargeBiasedProtocolRectangle

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Convexity
open scoped Classical in
-- At twice the mean error threshold, at least half the mass divided by the leaf bound survives.
example {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y))
    (P : RandomizedProtocol X Y) (f : X → Y → Bool) {ε : ℝ} (h : 0 ≤ ε)
    (err : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ (A : Set X) (B : Set Y) (b : Bool),
      let m := ∑ z : X × Y, if z.1 ∈ A ∧ z.2 ∈ B then μ.weights z else 0
      (1 - 1 / 2) / 2 ^ P.cost ≤ m ∧
        (∑ z : X × Y, if (z.1 ∈ A ∧ z.2 ∈ B) ∧ f z.1 z.2 ≠ b then μ.weights z else 0) ≤
          2 * ε * m :=
  exists_large_biased_rectangle μ P f h (by norm_num) err
