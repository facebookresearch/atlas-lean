/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.ChemotacticSecondVariation.Taylor

/-!
# Exact quadratic term for a linear coefficient and an affine multiplier
-/

open Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model

example (a c y q : ℝ) : residual id a c y q = y * q := by
  simp [Domains.Biology.CancerGenomics.ChemotacticTumourControl.Model.residual]
  ring

example (a c y q : ℝ) : quadratic id a c y q = y * q := by
  rw [quadratic, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
  simp
