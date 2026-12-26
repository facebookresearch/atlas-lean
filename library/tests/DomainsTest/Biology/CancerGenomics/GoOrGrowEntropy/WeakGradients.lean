/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.GoOrGrowEntropy.WeakGradients
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Spatial derivative of a nonconstant slice

The coordinate function on a one-dimensional model domain has weak derivative one.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsWeakPartialDerivOn)
open Domains.Biology.CancerGenomics.GoOrGrowHaptotaxis

example (M : EntropyModel 1) : IsWeakPartialDerivOn M.Ω 0 (fun x => x 0) (fun _ => 1) := by
  let L := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)
  have h : ContDiffOn ℝ 1 (fun x : E 1 => x 0) (closure M.Ω) := L.contDiff.contDiffOn
  intro ψ hψ
  rw [M.smooth_partial h 0 ψ hψ]
  apply congrArg Neg.neg
  apply setIntegral_congr_fun M.open_domain.measurableSet
  intro x hx
  have he := L.hasFDerivAt.hasFDerivWithinAt.fderivWithin
    (M.domain.uniqueDiffOn_closure x (subset_closure hx))
  change fderivWithin ℝ L (closure M.Ω) x (EuclideanSpace.single 0 1) * ψ x = 1 * ψ x
  rw [he]
  simp [L]
