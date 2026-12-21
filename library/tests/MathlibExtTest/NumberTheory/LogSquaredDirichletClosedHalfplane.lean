/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LogSquaredDirichletClosedHalfplane

open MetaMathlibExt

example : Summable (fun k : ℕ ↦
    ‖(1 : ℂ) / (((k + 2 : ℕ) : ℂ) ^ (1 : ℂ) * (Real.log (k + 2 : ℕ) : ℂ) ^ 2)‖) :=
  (log_squared_dirichlet_closed_halfplane 1).2 (by simp)
