/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.KineticProofreading
import Mathlib.Tactic.NormNum

/-!
# Tests for the two-stage error fraction

The examples apply
`WantedExt.Biology.Biophysics.KineticProofreadingWanted.twoStage_errorFraction`
with strictly positive rates, unequal on-rates and reverse entry rates, and distinct
steady-state concentrations. Swapping the substrates tests flux ratios below and above one.

Sources: J. J. Hopfield, "Kinetic proofreading: a new mechanism for reducing errors in
biosynthetic processes requiring high specificity", Proc. Natl. Acad. Sci. USA 71 (1974)
4135–4139, Eqs. [4]–[5].
-/

namespace DomainsTest.Biology.Biophysics.KineticProofreading

open WantedExt.Biology.Biophysics.KineticProofreadingWanted (TwoStageSteady twoStage_errorFraction)
open Domains.Biology.Biophysics.KineticProofreading (errorFraction)

example : (1 : ℝ) * (5 / 11) / (1 * (7 / 5)) = 25 / 77 := by
  calc
    (1 : ℝ) * (5 / 11) / (1 * (7 / 5)) = errorFraction 1 2 3 2 1 1 1 2 2 1 1 :=
      twoStage_errorFraction 1 2 3 2 1 1 1 2 2 1 1 1 (11 / 5) (7 / 5) (9 / 11) (5 / 11)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [TwoStageSteady]) (by norm_num [TwoStageSteady])
    _ = 25 / 77 := by norm_num [errorFraction]

example : (1 : ℝ) * (7 / 5) / (1 * (5 / 11)) = 77 / 25 := by
  calc
    (1 : ℝ) * (7 / 5) / (1 * (5 / 11)) = errorFraction 2 1 2 3 1 1 2 1 1 2 1 :=
      twoStage_errorFraction 2 1 2 3 1 1 2 1 1 2 1 1 (9 / 11) (5 / 11) (11 / 5) (7 / 5)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num [TwoStageSteady]) (by norm_num [TwoStageSteady])
    _ = 77 / 25 := by norm_num [errorFraction]

end DomainsTest.Biology.Biophysics.KineticProofreading
