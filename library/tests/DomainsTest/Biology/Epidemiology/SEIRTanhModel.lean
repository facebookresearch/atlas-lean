/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.SEIRTanhModel

/-! # Tests of the SEIR model with a hyperbolic-tangent transition -/

namespace DomainsTest.Biology.Epidemiology.SEIRTanhModel

open Domains.Biology.Epidemiology.SEIRTanhReproduction

example (S E I Rec : ℝ → ℝ) :
    IsTanhSolution 4 1 10 2 (1 / 3) (1 / 5) 100 S E I Rec ↔
      IsSolution (reproductionNumber 4 1 10 2) (1 / 3) (1 / 5) 100 S E I Rec := by
  simp [IsTanhSolution]

example (S E I Rec : ℝ → ℝ) : ¬ IsTanhSolution 4 1 10 0 (1 / 3) (1 / 5) 100 S E I Rec := by
  simp [IsTanhSolution]

end DomainsTest.Biology.Epidemiology.SEIRTanhModel
