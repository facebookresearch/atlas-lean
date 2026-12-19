/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.LinearMDPActionValues
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for action values in a linear MDP

One state, one action and two stages, with the reward `1` at each stage: a linear MDP in dimension
`1` with the feature `1`, the Dirac measure as signed measure and `θ_h = 1` at each stage. The
theorem writes the action value at stage `0` as `⟪φ, w⟫`, and the Dirac measure satisfies the
integrated normalization, so the weight has norm at most `2 H √d = 4`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace

namespace Cslib.Algorithms.Lean.MarkovDecision.LinearMDPActionValuesTests

-- The transitions stay in the only state; the reward is `1` at both stages.
noncomputable def P : Fin 2 → Kernel (Unit × Unit) Unit :=
  fun _ => Kernel.deterministic (fun _ => ()) measurable_const

def r : Fin 2 → Unit × Unit → ℝ := fun _ _ => 1

def π : Fin 2 → Unit → Unit := fun _ _ => ()

theorem hπ : ∀ h, Measurable (π h) := fun _ => measurable_const

theorem hr : ∀ h, Measurable (r h) := fun _ => measurable_const

theorem hr01 : ∀ h xa, r h xa ∈ Icc (0 : ℝ) 1 := fun _ _ => ⟨zero_le_one, le_rfl⟩

instance instIsMarkovKernelP (h : Fin 2) : IsMarkovKernel (P h) := by
  unfold P
  infer_instance

-- The feature `1`, the Dirac measure and `θ_h = 1`, in dimension `1`.
noncomputable def φ : Unit × Unit → EuclideanSpace ℝ (Fin 1) := fun _ => EuclideanSpace.single 0 1

noncomputable def μ : Fin 2 → Fin 1 → SignedMeasure Unit :=
  fun _ _ => (Measure.dirac ()).toSignedMeasure

noncomputable def θ : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun _ => EuclideanSpace.single 0 1

-- The process is a linear MDP with these signed measures and vectors.
theorem isLinearMDPStage (h : Fin 2) : IsLinearMDPStage (P h) (r h) φ (μ h) (θ h) where
  transition_eq xa B hB := by
    simp [P, φ, μ, Measure.toSignedMeasure_apply_measurable hB, Kernel.deterministic_apply]
  reward_eq xa := by simp [r, φ, θ]
  norm_mass_le := by simp [μ, EuclideanSpace.norm_eq]
  norm_le := by simp [θ]

theorem isLinearMDP : IsLinearMDP P r φ :=
  ⟨fun _ _ => inferInstance, hr, hr01, fun _ => by simp [φ],
    fun h => ⟨μ h, θ h, isLinearMDPStage h⟩⟩

-- The theorem writes the action value at stage `0` as `⟪φ, w⟫`.
example : EpisodicKernelMDP.actionValue P r π hπ 0 ((), ()) =
    ⟪φ ((), ()), θ 0 + WithLp.toLp 2 fun i =>
      ∫ᵛ x', EpisodicKernelMDP.policyValue P r π hπ (0 : Fin 2).succ x' ∂<•μ 0 i⟫_ℝ :=
  (EpisodicKernelMDP.actionValue_eq_inner_of_isLinearMDP isLinearMDP isLinearMDPStage π hπ 0).1 _

-- The Dirac measure satisfies the integrated normalization, so the weight has norm at most `4`.
example : ‖θ 0 + WithLp.toLp 2 fun i =>
    ∫ᵛ x', EpisodicKernelMDP.policyValue P r π hπ (0 : Fin 2).succ x' ∂<•μ 0 i‖ ≤ 4 := by
  have := (EpisodicKernelMDP.actionValue_eq_inner_of_isLinearMDP isLinearMDP isLinearMDPStage π
    hπ 0).2 (integratedNormalization_of_isProbabilityMeasure fun _ => Measure.dirac ())
  norm_num at this
  exact this

end Cslib.Algorithms.Lean.MarkovDecision.LinearMDPActionValuesTests
