/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SteadyStateSignSensitivity
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Tests for the structural sign test for steady-state sensitivities of chemical reaction
networks. -/

open Domains.Biology.SystemsBiology.SteadyStateSignSensitivity
open Matrix
open scoped NNReal

namespace DomainsTest.Biology.SystemsBiology.SteadyStateSignSensitivity

-- The isomerization of two species: reaction 0 turns species 0 into species 1, and reaction 1
-- turns species 1 back into species 0.
private def Γ₀ : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 1; 1, -1]

-- Each reaction has one reactant, its own species, with stoichiometry one.
private def A₀ : Matrix (Fin 2) (Fin 2) ℝ≥0 := 1

-- Mass-action rates `R(x) = x`, whose Jacobian is the identity matrix.
private noncomputable def massAction : ReactantMonotoneKinetics A₀ where
  rate x := x
  jacobian _ := 1
  hasFDerivAt_rate x _ := by
    have h : LinearMap.toContinuousLinearMap (Matrix.toLin' (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        ContinuousLinearMap.id ℝ (Fin 2 → ℝ) := by
      ext v i
      simp
    rw [h]
    exact hasFDerivAt_id x
  jacobian_pos_iff _ _ j k := by
    fin_cases j <;> fin_cases k <;> simp [A₀]
  jacobian_eq_zero_iff _ _ j k := by
    fin_cases j <;> fin_cases k <;> simp [A₀]

-- The states with equal coordinates are steady states, so curves of steady states exist.
example (t : ℝ) : Γ₀ *ᵥ massAction.rate (fun _ => t) = 0 := by
  ext i
  fin_cases i <;> simp [Γ₀, massAction, mulVec, dotProduct, Fin.sum_univ_two]

-- Along any curve of steady states, the sensitivity does not have the sign vector `(1, 0)`: the
-- row vector `(1, 0) Γ = (-1, 1)` of the row space gives the sign constraint `(-1, 1)`.
example (I : Set ℝ) (hI : IsOpen I) (x S : ℝ → Fin 2 → ℝ) (hpos : ∀ t ∈ I, ∀ j, 0 < x t j)
    (hss : ∀ t ∈ I, Γ₀ *ᵥ massAction.rate (x t) = 0) (hS : ∀ t ∈ I, HasDerivAt x (S t) t)
    (t : ℝ) (ht : t ∈ I) : ¬ (0 < S t 0 ∧ S t 1 = 0) := by
  rintro ⟨h0, h1⟩
  have key := (structural_sign_test Γ₀ A₀ massAction).2.2.2.2.2.2 0
    (fun _ => 0) (fun _ => 0) I x S hI hpos (fun u hu => ⟨hss u hu, rfl⟩) hS
    (fun u _ => by simpa using hasFDerivAt_const (0 : Fin 0 → ℝ) (x u)) t ht
  have hσ := (mem_stateSigns Γ₀ (massAction.jacobian (x t)) (0 : Matrix (Fin 0) (Fin 2) ℝ)
    (fun j => SignType.sign ((![1, 0] ᵥ* Γ₀ ᵥ* massAction.jacobian (x t)) j))).mpr
    (Or.inl ⟨_, rfl⟩)
  have hc := (signCompatible_iff _ _).mp (key.2.1 _ hσ)
  have hv : ![1, 0] ᵥ* Γ₀ ᵥ* massAction.jacobian (x t) = ![-1, 1] := by
    ext i
    fin_cases i <;> simp [Γ₀, massAction, vecMul, dotProduct, Fin.sum_univ_two]
  rw [hv] at hc
  obtain ⟨i, hi⟩ := hc.mpr ⟨0, by simp [sign_pos h0]⟩
  fin_cases i <;> simp [sign_pos h0, h1] at hi

end DomainsTest.Biology.SystemsBiology.SteadyStateSignSensitivity
