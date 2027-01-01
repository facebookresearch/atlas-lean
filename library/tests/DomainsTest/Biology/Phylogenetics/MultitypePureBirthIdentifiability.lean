/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.MultitypePureBirthIdentifiability

/-!
# Tests for the multitype pure-birth identifiability theorem

These tests check the boundary values of the edge-length and node CDFs at time zero, the first
column of the Krylov matrix, and the shape of
`WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted.identifiable_of_nodeCDF_eq` on a model
compared with itself.
-/

namespace DomainsTest.Biology.Phylogenetics.MultitypePureBirthIdentifiability

open WantedExt.Biology.MultitypePureBirthIdentifiabilityWanted
open scoped NNReal

/-- The edge-length CDF vanishes at time zero. -/
example {m : ℕ} (U : Matrix (Fin m) (Fin m) ℝ) (i : Fin m) : edgeLengthCDF U 0 i = 0 := by
  simp [edgeLengthCDF]

/-- The node CDF vanishes when the parental time is zero. -/
example {m : ℕ} (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (t₁ t₂ : ℝ≥0) : nodeCDF rates S u 0 t₁ t₂ = 0 := by
  simp [nodeCDF]

/-- The first column of the Krylov matrix is the all-ones vector. -/
example {m : ℕ} (U : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (i : Fin (m + 1)) :
    krylovMatrix U i 0 = 1 := by
  simp [krylovMatrix, Matrix.allOnesKrylov]

/-- A generic model compared with itself: the theorem returns some relabelling. -/
example {m : ℕ} (rates : Fin m → ℝ) (S : Matrix (Fin m) (Fin m) ℝ) (u : Fin m → ℝ)
    (h_rates_pos : ∀ i, 0 < rates i) (hS_pos : ∀ i j, i ≠ j → 0 < S i j)
    (hS_rows : ∀ i, ∑ j, S i j = 0) (h_rates_distinct : Function.Injective rates)
    (hK : (krylovMatrix (S - Matrix.diagonal rates)).det ≠ 0) (hu_pos : ∀ i, 0 < u i)
    (hu_eigen : ∃ ω : ℝ, Matrix.vecMul u (S + Matrix.diagonal rates) = ω • u) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, rates i = rates (σ i)) ∧ ∀ i j, S i j = S (σ i) (σ j) :=
  identifiable_of_nodeCDF_eq rates rates S S u u h_rates_pos hS_pos hS_rows h_rates_distinct hK
    hu_pos hu_eigen h_rates_pos hS_pos hS_rows fun _ _ _ => rfl

end DomainsTest.Biology.Phylogenetics.MultitypePureBirthIdentifiability
