/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.Ergodic.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Mathlib.MeasureTheory.Measure.MutuallySingular

@[expose] public section

/-!
# Tests for mutual singularity of distinct ergodic measures

Compile-time checks for `Ergodic.exists_measure_eq_one_measure_eq_zero_of_ne`: its conclusion gives
mutual singularity in Mathlib's sense (`MeasureTheory.Measure.MutuallySingular`), and the Dirac
measures at the two points of `Bool`, both ergodic for the identity map, are separated by a
measurable set.
-/

open MeasureTheory Filter

namespace MathlibExtTest.Dynamics.Ergodic.MutuallySingular

variable {X : Type*} [MeasurableSpace X] {T : X → X} {μ ν : Measure X}

-- The set from the theorem, or rather its complement, witnesses `μ ⟂ₘ ν`.
example [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hμ : Ergodic T μ) (hν : Ergodic T ν)
    (hne : μ ≠ ν) : μ ⟂ₘ ν := by
  obtain ⟨S, hS, h1, h0⟩ := hμ.exists_measure_eq_one_measure_eq_zero_of_ne hν hne
  exact ⟨Sᶜ, hS.compl, (prob_compl_eq_zero_iff hS).mpr h1, by rwa [compl_compl]⟩

-- Each Dirac measure on `Bool` is ergodic for the identity, and the two are different.
example : ∃ S : Set Bool, MeasurableSet S ∧ Measure.dirac true S = 1 ∧
    Measure.dirac false S = 0 := by
  have herg : ∀ b : Bool, Ergodic id (Measure.dirac b) := fun b =>
    Ergodic.of_preimage_eq (MeasurePreserving.id _) fun s _ _ => by
      rw [ae_dirac_eq]
      exact EventuallyConst.of_tendsto (tendsto_pure_pure _ _)
  refine (herg true).exists_measure_eq_one_measure_eq_zero_of_ne (herg false) fun h => ?_
  have h' := congrArg (fun m : Measure Bool => m {true}) h
  simp at h'

end MathlibExtTest.Dynamics.Ergodic.MutuallySingular
