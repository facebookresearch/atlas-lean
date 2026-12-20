/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.EpisodicKernelMDP
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Tests for values of Markov policies in episodic MDPs with measurable kernels

* One state, one action and two stages, with the reward `1` at each stage: the values at the
  stages `0`, `1` and `2` are `2`, `1` and `0`, by the Bellman equation and the value `0` at the
  last stage, and the action value at stage `0` is `2`.
* Two states `0` and `1`, one action and two stages, with a deterministic move to `1` and the
  rewards `1/8` and `1/4` at stage `0` and `1/2` and `1` at stage `1` in the states `0` and `1`:
  the return of the trajectory `(0, 1, 1)` is `1/8 + 1`, and the value at stage `0` in `0` is
  `9/8`. Reading the wrong state or the wrong stage would give `5/8` or `3/4`.
-/

@[expose] public section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace Cslib.Algorithms.Lean.MarkovDecision.EpisodicKernelMDPTests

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

theorem value_two : EpisodicKernelMDP.policyValue P r π hπ 2 () = 0 :=
  EpisodicKernelMDP.policyValue_last hπ ()

theorem value_one : EpisodicKernelMDP.policyValue P r π hπ 1 () = 1 := by
  have := EpisodicKernelMDP.policyValue_castSucc (P := P) hr hr01 hπ 1 ()
  rw [show Fin.castSucc (1 : Fin 2) = 1 from rfl] at this
  rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (1 : Fin 2) = 2 from rfl]
  have h2 : ∀ x : Unit, EpisodicKernelMDP.policyValue P r π hπ 2 x = 0 := fun _ => value_two
  simp [h2, r]

theorem value_zero : EpisodicKernelMDP.policyValue P r π hπ 0 () = 2 := by
  have := EpisodicKernelMDP.policyValue_castSucc (P := P) hr hr01 hπ 0 ()
  rw [show Fin.castSucc (0 : Fin 2) = 0 from rfl] at this
  rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (0 : Fin 2) = 1 from rfl]
  have h1 : ∀ x : Unit, EpisodicKernelMDP.policyValue P r π hπ 1 x = 1 := fun _ => value_one
  simp [h1, r]
  norm_num

theorem actionValue_zero : EpisodicKernelMDP.actionValue P r π hπ 0 ((), ()) = 2 := by
  rw [show ((), ()) = ((), π 0 ()) from rfl, ← EpisodicKernelMDP.policyValue_castSucc hr hr01 hπ]
  exact value_zero

/-! ### Two states -/

-- The transitions always move to the state `1`.
noncomputable def P₂ : Fin 2 → Kernel (Fin 2 × Unit) (Fin 2) :=
  fun _ => Kernel.deterministic (fun _ => 1) measurable_const

-- Stage- and state-dependent rewards: `1/8` and `1/4` at stage `0`, `1/2` and `1` at stage `1`.
noncomputable def r₂ : Fin 2 → Fin 2 × Unit → ℝ := fun h xa =>
  if h = 0 then (if xa.1 = 0 then 1 / 8 else 1 / 4) else (if xa.1 = 0 then 1 / 2 else 1)

def π₂ : Fin 2 → Fin 2 → Unit := fun _ _ => ()

theorem hπ₂ : ∀ h, Measurable (π₂ h) := fun _ => measurable_const

theorem hr₂ : ∀ h, Measurable (r₂ h) := fun _ => measurable_of_finite _

theorem hr₂01 : ∀ h xa, r₂ h xa ∈ Icc (0 : ℝ) 1 := by
  intro h xa
  unfold r₂
  split_ifs <;> norm_num

instance instIsMarkovKernelP₂ (h : Fin 2) : IsMarkovKernel (P₂ h) := by
  unfold P₂
  infer_instance

-- The return of the trajectory `(0, 1, 1)` from stage `0` reads the state `0` at stage `0` and the
-- state `1` at stage `1`.
example : EpisodicKernelMDP.trajectoryReturn r₂ π₂ 2 0 rfl ![0, 1, 1] = 9 / 8 := by
  simp [EpisodicKernelMDP.trajectoryReturn, r₂, Fin.sum_univ_two]
  norm_num

-- The value at stage `0` in the state `0` is `1/8 + 1`, by the Bellman equation twice.
example : EpisodicKernelMDP.policyValue P₂ r₂ π₂ hπ₂ 0 0 = 9 / 8 := by
  have h2 : ∀ x : Fin 2, EpisodicKernelMDP.policyValue P₂ r₂ π₂ hπ₂ 2 x = 0 :=
    fun x => EpisodicKernelMDP.policyValue_last hπ₂ x
  have h1 : EpisodicKernelMDP.policyValue P₂ r₂ π₂ hπ₂ 1 1 = 1 := by
    have := EpisodicKernelMDP.policyValue_castSucc (P := P₂) hr₂ hr₂01 hπ₂ 1 1
    rw [show Fin.castSucc (1 : Fin 2) = 1 from rfl] at this
    rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (1 : Fin 2) = 2 from rfl]
    simp [h2, r₂, P₂, Kernel.deterministic_apply]
  have := EpisodicKernelMDP.policyValue_castSucc (P := P₂) hr₂ hr₂01 hπ₂ 0 0
  rw [show Fin.castSucc (0 : Fin 2) = 0 from rfl] at this
  rw [this, EpisodicKernelMDP.actionValue, show Fin.succ (0 : Fin 2) = 1 from rfl]
  simp [h1, r₂, P₂, Kernel.deterministic_apply]
  norm_num

end Cslib.Algorithms.Lean.MarkovDecision.EpisodicKernelMDPTests
