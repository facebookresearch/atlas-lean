/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.Collar
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Vanishing Laplacian integral

Apply the zero-flux identity to the gradient of a Neumann field on the closure.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example {n : ℕ} (M : EntropyModel n) {u : E n → ℝ} (hu : ContDiffOn ℝ 2 u (closure M.Ω))
    (hn : ∀ x ∈ frontier M.Ω, normalDeriv M.Ω M.ρ u x = 0) :
    (∫ x in M.Ω, M.divField (M.dx u) x) = 0 := by
  apply M.zero_flux
  · intro i
    exact (hu.fderivWithin M.domain.uniqueDiffOn_closure (by norm_num :
      (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiffOn_const
  · intro x hx
    rw [M.normal_gradient, hn x hx]
