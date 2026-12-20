/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ProtocolGoodRectangleFamily

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open Convexity

-- Taking L=2 leaves at least half of the joint input mass in low-error leaves.
open scoped Classical in
example {X Y : Type*} [Fintype X] [Fintype Y] (μ : StdSimplex ℝ (X × Y))
    (P : RandomizedProtocol X Y) (f : X → Y → Bool) {ε : ℝ} (hε : 0 ≤ ε)
    (he : P.weights.sum (fun p w => w * distError μ p f) ≤ ε) :
    ∃ (G : Finset (List Bool)) (A : List Bool → Set X) (B : List Bool → Set Y),
      G.card ≤ 2^P.cost ∧ (1-1/(2:ℝ) ≤ ∑ z : X × Y,
        if ∃ t ∈ G, z.1 ∈ A t ∧ z.2 ∈ B t then μ.weights z else 0) := by
  obtain ⟨G,A,B,_,size,_,mass,_⟩ :=
    protocol_good_rectangle_family μ P f hε (zero_lt_two : 0 < (2:ℝ)) he
  exact ⟨G,A,B,size,mass⟩
