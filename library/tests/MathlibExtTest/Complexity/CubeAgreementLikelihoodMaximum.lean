/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.CubeAgreementLikelihoodMaximum
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open BooleanCube Finset
open scoped BigOperators

open Set

example {n : ℕ} (hn : 0 < n) (x : BoolCube n) (r : ℝ) (hr : r ∈ Icc (-1:ℝ) 1) :
    (∏ i, (1+r*cubeVal (x i)*cubeVal (x i))/2) = ((1+r)/2)^n := by
  have h := (cube_agreement_likelihood_maximum hn x x).2 r hr
  simpa using h.1
