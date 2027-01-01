/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Combinatorics.BinaryChvatalSankoffDancikPatersonUpperBound

open MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

/-- Clearing the denominator gives the catalogue endpoint in millionths. -/
example : C31a * 1000000 ≤ 837623 :=
  (le_div_iff₀ (by norm_num : (0 : ℝ) < 1000000)).mp dancikPatersonUpperBound_wanted
