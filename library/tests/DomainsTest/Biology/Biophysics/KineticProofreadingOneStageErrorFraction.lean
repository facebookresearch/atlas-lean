/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.KineticProofreadingOneStageErrorFraction
import Mathlib.Tactic.NormNum

/-!
# Tests for the one-stage error fraction

With association rate `2`, dissociation rates `1` and `4`, product formation rate `2`,
and free site concentration `3`, the complex concentrations `2` and `1` satisfy the
steady-state equations. Applying `oneStage_errorFraction` gives a product flux ratio of `1/2`.
-/

namespace DomainsTest.Biology.Biophysics.KineticProofreadingOneStageErrorFraction

open WantedExt.Biology.Biophysics.KineticProofreadingWanted (OneStageSteady oneStage_errorFraction)

example : (2 : ℝ) * 1 / (2 * 2) = 1 / 2 := by
  calc
    (2 : ℝ) * 1 / (2 * 2) = (2 + 1) / (2 + 4) :=
      oneStage_errorFraction 2 1 4 2 3 2 1 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num [OneStageSteady]) (by norm_num [OneStageSteady])
    _ = 1 / 2 := by norm_num

end DomainsTest.Biology.Biophysics.KineticProofreadingOneStageErrorFraction
