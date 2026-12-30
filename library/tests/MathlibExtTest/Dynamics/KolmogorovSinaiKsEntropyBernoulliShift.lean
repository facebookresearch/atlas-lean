/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Dynamics.KolmogorovSinaiKsEntropyBernoulliShift

/-!
# Tests for the Kolmogorov–Sinai entropy of a Bernoulli shift

* The shift on `ℕ → Bool` with the point mass at `true` has entropy zero.
* For any probability measure on a finite alphabet with measurable singletons, the entropy of the
  Bernoulli shift equals its entropy relative to the time-zero partition.
-/

open MeasureTheory
open MathlibExt.Dynamics.Ergodic.KolmogorovSinaiEntropy MathlibExt.Dynamics.Ergodic.BernoulliShift
open MathlibExt.Dynamics.Ergodic.BernoulliEntropy MathlibExt.Dynamics.KolmogorovSinaiWanted

example : ksEntropy (Measure.infinitePi fun _ : ℕ => Measure.dirac true)
    (shift : (ℕ → Bool) → ℕ → Bool) = 0 := by
  rw [ksEntropy_bernoulliShift]
  simp [Set.indicator]

example {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S] (p : Measure S)
    [IsProbabilityMeasure p] :
    ksEntropy (Measure.infinitePi fun _ : ℕ => p) (shift : (ℕ → S) → ℕ → S) =
      entropyRel (Measure.infinitePi fun _ : ℕ => p) shift timeZeroPartition := by
  rw [ksEntropy_bernoulliShift, entropyRel_timeZero]
