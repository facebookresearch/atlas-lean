/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.PartialHadamardDavisCubicSharpWanted
import Mathlib.Tactic.NormNum

namespace MathlibExtTest.Combinatorics.PartialHadamardDavisCubicSharpWanted

open MathlibExt.Combinatorics.PartialHadamard
open MathlibExt.Combinatorics.PartialHadamardWanted

example : ¬ IsLeadingAdmissible (5 / 2) :=
  davisCubicSharp_wanted _ (by norm_num)

example {α : ℝ} (h : IsLeadingAdmissible α) : 3 ≤ α :=
  le_of_not_gt fun hα => davisCubicSharp_wanted α hα h

end MathlibExtTest.Combinatorics.PartialHadamardDavisCubicSharpWanted
