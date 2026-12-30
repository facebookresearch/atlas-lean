/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.LatentGrangerDeviance

/-!
# Tests for latent Granger deviance

A two-patch, one-lag specification has just one directed coefficient under test.
The reduced parameter suppresses that coefficient but keeps process variances. A constant
likelihood has zero bias in both models even though both Hessians are singular.
-/

namespace DomainsTest.Biology.Neuroscience.LatentGrangerDeviance

open WantedExt.Biology.LatentGrangerDevianceWanted

private abbrev pair : Specification := ⟨2, 1, 1, 1, 0, 1⟩

example : degrees pair = 1 ∧ fullVARCount pair = 4 ∧ reducedVARCount pair = 3 := by decide

example (x : Nuisance pair → ℝ) (d : Link pair → ℝ) :
    varMatrix pair (localParameter pair x d 1) 0 (0, 0) (1, 0) = d (0, 0, 0) := by
  simp [varMatrix, localParameter, pair]

example (x : Nuisance pair → ℝ) :
    varMatrix pair (reducedParameter pair x) 0 (0, 0) (1, 0) = 0 ∧
    processCovariance pair (reducedParameter pair x) (1, 0) (1, 0) = x (.inr (1, 0)) := by
  simp [varMatrix, processCovariance, reducedParameter, pair]

example (s : Specification) (x : Nuisance s → ℝ) (θ : Parameter s) (c : ℝ) :
    debiasedDeviance s (fun _ => c) θ x = 0 := by
  have hzero {ι : Type} [Fintype ι] (u : ι → ℝ) : likelihoodScore (fun _ => c) u = 0 := by
    ext i
    simp [likelihoodScore]
  simp [debiasedDeviance, regularizationBias, hzero]

example (s : Specification) (I : Matrix (Index s) (Index s) ℝ) :
    noncentrality s I 0 = 0 := by simp [noncentrality]

end DomainsTest.Biology.Neuroscience.LatentGrangerDeviance
