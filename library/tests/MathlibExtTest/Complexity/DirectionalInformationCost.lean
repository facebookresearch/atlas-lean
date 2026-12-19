/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.DirectionalInformationCost

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open InformationTheory

-- Alice learns nothing about Bob's input from an Alice-only protocol once her input is fixed.
example {X Y : Type*} [Fintype X] [Fintype Y] (g : X → Bool) (μ : PMF (X × Y)) :
    let P : Protocol X Y := .alice g (.output false) (.output true)
    let M := fun z : X × Y => (⟨P.transcript z.1 z.2, P.transcript_mem_leaves z.1 z.2⟩ : P.leaves)
    finiteConditionalMutualInformation (μ.map fun z => (z.2,M z,z.1)) = 0 := by
  intro P M
  have h := (information_le_expected_bits P μ).2
  have noBits (z : X × Y) : (P.bitsSent z.1 z.2).2 = 0 := by
    cases e : g z.1 <;> simp [P,Protocol.bitsSent,e]
  exact le_antisymm (by simpa only [noBits, Nat.cast_zero, mul_zero, sum_const_zero] using h)
    (finiteConditionalMutualInformation_nonneg _)
