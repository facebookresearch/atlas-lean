/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BiasedParityTransport
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) (p : Fin 4 → ℝ) (hp : ∀ i, p i ∈ Set.Ioo 0 1)
    (deg : MultilinearDegreeLE 4 f 2) :=
  (biased_parity_transport f p hp).2 2 deg univ (by decide)
