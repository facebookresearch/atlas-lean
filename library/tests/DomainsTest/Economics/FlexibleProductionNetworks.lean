/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.FlexibleProductionNetworks

/-! # Tests for flexible production networks -/

namespace DomainsTest.Economics.FlexibleProductionNetworks

open WantedExt.Economics.ProductionNetworkWithEntryWanted
open Domains.Economics.FlexibleProductionNetworks

-- If GDP with the old optimal operating set does not fall after a change in productivities,
-- optimal GDP does not fall either.
example (n : ℕ) (β : Fin n → ℝ) (hβ : ∀ j, 0 ≤ β j) (σ : ℝ) (hσ : 1 < σ) (f : Fin n → ℝ)
    (hf : ∀ j, 0 ≤ f j) (Ω : Fin n → Fin n → ℝ) (hΩ : ∀ i j, 0 ≤ Ω i j)
    (hΩpos : ∀ j, 0 < ∑ i, Ω i j) (ε : Fin n → ℝ) (hε : ∀ j, 1 < ε j) (α : Fin n → ℝ)
    (hα : ∀ j, 0 < 1 - α j ∧ 1 - α j < 1) (A : ℝ) (hA : 0 < A) :
    let P : Set (Fin n → ℝ) := {z | ∀ j, 0 < z j}
    let Θ : Set (Fin n → ℝ) := {θ | ∀ j, θ j = 0 ∨ θ j = 1}
    let C : (Fin n → ℝ) → (Fin n → ℝ) → ℝ := fun θ z =>
      if hz : ∀ j, 0 < z j then
        sSup {y | ∃ c x l,
          (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.Feasible
            c x l θ ∧
          (productionNetworkWithEntry n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α hα A hA z hz).1.consumption
            c = y}
      else 0
    ∀ θstar : (Fin n → ℝ) → Fin n → ℝ,
      (∀ z ∈ P, θstar z ∈ Θ ∧ ∀ θ ∈ Θ, C θ z ≤ C (θstar z) z) →
      ∀ z ∈ P, ∀ z' ∈ P, C (θstar z) z ≤ C (θstar z) z' → C (θstar z) z ≤ C (θstar z') z' := by
  intro P Θ C θstar hmax z hz z' hz' hgain
  have h := (fixedNetworkGain_le_optimalGain_and_continuousOn n β hβ σ hσ f hf Ω hΩ hΩpos ε hε α
    hα A hA θstar hmax).1 z hz z' hz'
  linarith

end DomainsTest.Economics.FlexibleProductionNetworks
