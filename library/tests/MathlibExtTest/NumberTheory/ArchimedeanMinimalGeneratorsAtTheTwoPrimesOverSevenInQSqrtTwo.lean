/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ArchimedeanMinimalGeneratorsAtTheTwoPrimesOverSevenInQSqrtTwo

open MetaMathlibExt

example (j : ℤ) :
    let E := 1 + Real.sqrt 2
    let t := Real.log ((3 + Real.sqrt 2) / (3 - Real.sqrt 2)) / (2 * Real.log E)
    E ^ |(j : ℝ) * t - (round ((j : ℝ) * t) : ℤ)| < Real.sqrt E :=
  sharp_normalized_bound_for_split_seven.2.2 j
