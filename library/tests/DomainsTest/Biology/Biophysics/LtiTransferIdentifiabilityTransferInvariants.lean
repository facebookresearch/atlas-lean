/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferInvariants
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Tests for the completeness of the LTI transfer invariants on a one-state structure whose state
matrix depends on the parameter only through its square: `θ` and `-θ` have the same invariant
vector, so they give the same responses for every admissible input, and `-θ` lies in the
indistinguishable set of `θ`.
-/

namespace DomainsTest.Biology.LtiTransferIdentifiabilityTransferInvariants

open WantedExt.Biology.LtiTransferIdentifiabilityWanted
open scoped Matrix

/-- One-state structure with decay rate `θ₀²`, unit input and output gains, and unit initial
state. -/
noncomputable def signStruct : LTIStructure 1 1 1 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun θ => !![-(θ 0) ^ 2]
  B := fun _ => !![1]
  C := fun _ => !![1]
  x0 := fun _ => ![1]

/-- The invariant vectors of `θ` and `-θ` agree. -/
theorem signStruct_transferInvariants_neg (θ : Fin 1 → ℝ) :
    transferInvariants signStruct (-θ) = transferInvariants signStruct θ := by
  have hA : signStruct.A (-θ) = signStruct.A θ := by simp [signStruct]
  simp only [transferInvariants, transferV, transferW,
    WantedExt.Biology.LtiTransferIdentifiabilityWanted.resolvent, hA]
  rfl

/-- The completeness theorem applied to `signStruct` with horizon `1`. -/
theorem signStruct_complete :
    (∀ θ ∈ signStruct.Theta, ∀ θ' ∈ signStruct.Theta,
      SameOutput signStruct 1 θ θ' ↔
        transferInvariants signStruct θ' = transferInvariants signStruct θ) ∧
    (∀ θ ∈ signStruct.Theta,
      indistinguishableSet signStruct 1 θ = invariantFiber signStruct θ) :=
  transferInvariants_complete 1 1 1 1 one_pos one_pos one_pos signStruct Set.univ_nonempty 1
    one_pos fun h => absurd h one_ne_zero

/-- The parameters `0` and `1` have different transfer invariants. -/
theorem signStruct_transferInvariants_one_ne_zero :
    transferInvariants signStruct (![1] : Fin 1 → ℝ) ≠
      transferInvariants signStruct (![0] : Fin 1 → ℝ) := by
  intro hφ
  have hsame : SameOutput signStruct 1 (![0] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ) :=
    (sameOutput_iff_transferInvariants_eq signStruct one_pos
      (![0] : Fin 1 → ℝ) (![1] : Fin 1 → ℝ)).2 hφ
  have hA0 : signStruct.A (![0] : Fin 1 → ℝ) = Matrix.diagonal (![0] : Fin 1 → ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [signStruct]
  have hA1 : signStruct.A (![1] : Fin 1 → ℝ) = Matrix.diagonal (![-1] : Fin 1 → ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [signStruct]
  have hout := hsame (fun _ => 0) continuousOn_const (1 : ℝ) (by simp)
  have hcoord := congrFun hout 0
  simp only [output] at hcoord
  simp only [hA1, hA0] at hcoord
  simp [signStruct, Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ] at hcoord

/-- The parameter `1` is not in the indistinguishable set of the parameter `0`. -/
example :
    (![1] : Fin 1 → ℝ) ∉ indistinguishableSet signStruct 1 (![0] : Fin 1 → ℝ) := by
  rw [indistinguishableSet_eq_invariantFiber signStruct one_pos]
  simp only [invariantFiber, Set.mem_ofPred_eq]
  exact fun h => signStruct_transferInvariants_one_ne_zero h.2

/-- `θ` and `-θ` give the same responses on `[0, 1]` for every admissible input. -/
example (θ : Fin 1 → ℝ) : SameOutput signStruct 1 θ (-θ) :=
  (signStruct_complete.1 θ (Set.mem_univ _) (-θ) (Set.mem_univ _)).2
    (signStruct_transferInvariants_neg θ)

/-- `-θ` lies in the indistinguishable set of `θ`. -/
example (θ : Fin 1 → ℝ) : -θ ∈ indistinguishableSet signStruct 1 θ := by
  rw [signStruct_complete.2 θ (Set.mem_univ _)]
  exact ⟨Set.mem_univ _, signStruct_transferInvariants_neg θ⟩

end DomainsTest.Biology.LtiTransferIdentifiabilityTransferInvariants
