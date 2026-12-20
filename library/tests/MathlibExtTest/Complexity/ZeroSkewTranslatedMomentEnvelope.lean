/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ZeroSkewTranslatedMomentEnvelope
import Mathlib.Tactic.NormNum

open MathlibExt.Probability Finset
open scoped BigOperators

example {I : Type*} [Fintype I] (p x : I → ℝ) (mass : (∑ i, p i) = 1)
    (mean : (∑ i, p i * x i) = 0) (var : (∑ i, p i * x i^2) = 1)
    (third : (∑ i, p i * x i^3) = 0) (fourth : (∑ i, p i * x i^4) = 3) (t : ℝ) :
    (∑ i, p i * (x i+t)^4) / (∑ i, p i * (x i+t)^2)^2 = 3 ↔ t = 0 := by
  simpa [fourth] using (zero_skew_translated_moment_envelope p x mass mean var third).2 t
