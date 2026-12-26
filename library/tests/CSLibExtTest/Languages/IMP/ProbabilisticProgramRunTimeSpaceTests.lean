/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.IMP.ProbabilisticProgramRunTimeSpace

/-!
# Consumer tests for run-times

These examples check the structure that `ProbabilisticProgram.RunTime` carries as a reducible
function type: the order compares values state by state, the least run-time is zero everywhere,
suprema of ω-chains are computed state by state, and constants, sums, scalar multiples, maxima and
products with a function bounded by one are evaluated state by state.
-/

open OmegaCompletePartialOrder Cslib.IMP.ProbabilisticProgram

namespace CSLibExtTest.Languages.IMP.ProbabilisticProgramRunTimeSpaceTests

variable {Var Val : Type*}

/-- The order on run-times compares the two values at every state. -/
example (f g : RunTime Var Val) : f ≤ g ↔ ∀ σ, f σ ≤ g σ :=
  Pi.le_def

/-- Run-times form an ω-complete partial order. -/
noncomputable example : OmegaCompletePartialOrder (RunTime Var Val) :=
  inferInstance

/-- The least run-time is the constant zero. -/
example : (⊥ : RunTime Var Val) = 0 :=
  rfl

/-- At each state, an ω-chain of run-times has as supremum the supremum of its values there. -/
example (c : Chain (RunTime Var Val)) (σ : Var → Val) : ωSup c σ = ⨆ n, c n σ := by
  change sSup (Set.range fun n ↦ c n σ) = _
  exact sSup_range

/-- Constants, sums, scalar multiples and pointwise maxima are evaluated at each state. -/
example (f g : RunTime Var Val) (r : ENNReal) (σ : Var → Val) :
    (1 : RunTime Var Val) σ = 1 ∧ (f + g) σ = f σ + g σ ∧ (r • f) σ = r * f σ ∧
      (f ⊔ g) σ = max (f σ) (g σ) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The product of a run-time with a function bounded by one is evaluated at each state, and it
stays below the run-time. -/
example (p f : RunTime Var Val) (hp : ∀ σ, p σ ≤ 1) : (∀ σ, (p * f) σ = p σ * f σ) ∧ p * f ≤ f :=
  ⟨fun _ => rfl, fun σ => mul_le_of_le_one_left zero_le (hp σ)⟩

end CSLibExtTest.Languages.IMP.ProbabilisticProgramRunTimeSpaceTests
