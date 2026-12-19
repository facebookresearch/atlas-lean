/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Physiology.KNDyNetwork
import Mathlib.Tactic.NormNum

namespace DomainsTest.Biology.Physiology.KNDyNetwork

open Domains.Biology.Physiology.KNDyNetwork

private def onePos : Set.Ioi (0 : ℝ) := ⟨1, by norm_num⟩
private def twoPos : Set.Ioi (0 : ℝ) := ⟨2, by norm_num⟩

-- At rest only the prescribed basal input contributes to the firing-rate drive.
example (e : ℝ) :
    vectorField onePos onePos onePos onePos onePos onePos onePos onePos onePos onePos onePos
        e 0 0 0 =
      (0, 0, (1 - Real.exp (-1)) / (1 + Real.exp (-1))) := by
  norm_num [vectorField, onePos]

-- At the three half-maximal levels, both activity and inhibition contribute a factor of 1/2.
-- A negative independent contribution is allowed; here it cancels the NKB excitation term.
example :
    vectorField onePos onePos onePos onePos onePos onePos onePos onePos onePos onePos onePos
        (-(1 / 2)) 1 1 1 =
      (-(1 / 2), -(3 / 4), (1 - Real.exp (-1)) / (1 + Real.exp (-1)) - 1) := by
  norm_num [vectorField, onePos]

-- With no peptide concentrations and firing rate two, the input is 1 + 2 * 1 * 2 = 5.
example :
    vectorField onePos onePos onePos onePos onePos onePos onePos onePos onePos twoPos onePos
        1 0 0 2 =
      (4 / 5, 4 / 5, (1 - Real.exp (-5)) / (1 + Real.exp (-5)) - 2) := by
  norm_num [vectorField, onePos, twoPos]

end DomainsTest.Biology.Physiology.KNDyNetwork
