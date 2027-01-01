/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.PeriodicInvolutionOddProduct

open MathlibExt.GroupTheory.InvolutionOddProductCentralKourovka11Problem13Wanted

example (G : Type*) [Group G] :
    oddCore G = sSup {N : Subgroup G | N.Normal ∧ ∀ x ∈ N, Odd (orderOf x)} := rfl

example :
    periodicInvolutionCentralModOddCore =
      (∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) → ∀ i : G, orderOf i = 2 →
        (∀ g : G, Odd (orderOf (g⁻¹ * i * g * i))) → ∀ g : G, g * i * g⁻¹ * i⁻¹ ∈ oddCore G) :=
  rfl

-- Recover the existential statement with both orientations and the full odd core.
example :
    ∃ (G : Type) (_ : Group G), (∀ g : G, IsOfFinOrder g) ∧
      ∃ i : G, orderOf i = 2 ∧ (∀ g : G, Odd (orderOf (g⁻¹ * i * g * i))) ∧
        ∃ g : G, g * i * g⁻¹ * i⁻¹ ∉
          sSup {N : Subgroup G | N.Normal ∧ ∀ x ∈ N, Odd (orderOf x)} := by
  by_contra h
  apply periodicInvolutionCentralModOddCore_refuted
  intro G _ hG i hi ho g
  by_contra hg
  exact h ⟨G, inferInstance, hG, i, hi, ho, g, hg⟩
