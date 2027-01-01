/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.CSP.BasicSDPValue
import Mathlib.Tactic.NormNum

open Cslib.Complexity.CSP
open scoped RealInnerProductSpace

namespace CSLibExtTest.BasicSDPValue

/-! One nullary constraint of payoff `1` and one variable, which no constraint uses. -/

private noncomputable def onePayoff : Unit → (Fin 0 → Fin 2) → Set.Icc (0 : ℝ) 1 := fun _ _ ↦ 1

private noncomputable def nullary : PayoffInstance Unit onePayoff :=
  ⟨PMF.pure ((), Fin.elim0)⟩

private noncomputable def localLaw : Unit × (Fin 0 → Unit) → PMF (Fin 0 → Fin 2) :=
  fun _ ↦ PMF.pure Fin.elim0

-- On an unused variable the vectors need only sum to the unit vector, here `1/2 + 1/2 = 1`.
example : nullary.IsBasicSDPSumSolution (fun _ _ ↦ (1 / 2 : ℝ)) 1 localLaw := by
  refine ⟨fun c _ i ↦ i.elim0, fun v ↦ ?_, by simp⟩
  norm_num

-- These vectors violate `IsBasicSDPSolution`, so the two forms differ on unused variables.
example : ¬nullary.IsBasicSDPSolution (fun _ _ ↦ (1 / 2 : ℝ)) 1 localLaw := by
  intro h
  have := h.2.1 () 0
  rw [Real.inner_apply] at this
  norm_num at this

-- The two forms allow the same local distributions.
example : ∃ b : Unit → Fin 2 → ℝ, nullary.IsBasicSDPSolution b 1 localLaw := by
  refine (nullary.exists_isBasicSDPSolution_iff 1 localLaw).2 ⟨fun _ _ ↦ 1 / 2, ?_⟩
  refine ⟨fun c _ i ↦ i.elim0, fun v ↦ ?_, by simp⟩
  norm_num

/-! An instance without variables: no vector `b v a` exists, and the value is still attained. -/

private noncomputable def halfPayoff : Unit → (Fin 0 → Fin 2) → Set.Icc (0 : ℝ) 1 :=
  fun _ _ ↦ ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def noVariables : PayoffInstance Empty halfPayoff :=
  ⟨PMF.pure ((), Fin.elim0)⟩

-- The only payoff is `1/2`, so the value of the relaxation is `1/2`.
example : noVariables.sdpValue = 1 / 2 := by
  obtain ⟨-, -, μ, -, h⟩ := (noVariables.isGreatest_sdpValue (N := 1) (by simp) one_pos).1
  rw [← h, PayoffInstance.sdpObjective, Finset.sum_eq_single ((), Fin.elim0),
    Fintype.sum_unique]
  · have hμ y : (μ ((), Fin.elim0) y).toReal = 1 := by
      rw [← ENNReal.toReal_one, ← (μ ((), Fin.elim0)).tsum_coe,
        tsum_eq_single y fun z hz ↦ (hz (Subsingleton.elim z y)).elim]
    rw [hμ]
    simp [noVariables, halfPayoff]
  · intro c _ hc
    exact (hc (Subsingleton.elim _ _)).elim
  · simp

end CSLibExtTest.BasicSDPValue
