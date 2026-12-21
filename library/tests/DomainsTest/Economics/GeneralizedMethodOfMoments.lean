/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.GeneralizedMethodOfMoments

/-!
# Tests for the generalized method of moments model and estimator

Just-identification and overidentification are exclusive and, since a model has at least as
many moments as parameters, exhaustive; a GMM estimator lies in the parameter space and attains
the least criterion value there.
-/

@[expose] public section

namespace MathlibExtTest.Economics.GeneralizedMethodOfMoments

open MeasureTheory
open _root_.MathlibExt.Economics.GeneralizedMethodOfMoments

variable {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] (M : GMMMomentModel W Ω μ)

theorem justIdentified_iff : JustIdentified M ↔ M.m = M.k := Iff.rfl

theorem not_justIdentified_of_overidentified (h : Overidentified M) : ¬ JustIdentified M := by
  unfold Overidentified at h
  unfold JustIdentified
  omega

theorem justIdentified_or_overidentified : JustIdentified M ∨ Overidentified M := by
  unfold JustIdentified Overidentified
  have := M.hkm
  omega

theorem isGMMEstimator_mem {n : ℕ} {ω : Ω} {θ : Fin M.k → ℝ}
    (h : IsGMMEstimator M n ω θ) : θ ∈ M.Theta :=
  h.1

theorem isGMMEstimator_le {n : ℕ} {ω : Ω} {θ θ' : Fin M.k → ℝ}
    (h : IsGMMEstimator M n ω θ) (hθ' : θ' ∈ M.Theta) :
    gmmCriterion M n θ ω ≤ gmmCriterion M n θ' ω :=
  isMinOn_iff.mp h.2 θ' hθ'

end MathlibExtTest.Economics.GeneralizedMethodOfMoments
