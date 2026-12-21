/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.AdjacentDegreeStabilityEnvelope
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example (f : BoolCube 4 → ℝ) :=
  (adjacent_degree_stability_envelope f (1/3) ⟨by norm_num,by norm_num⟩ 2).2
