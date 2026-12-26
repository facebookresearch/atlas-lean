/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.WirsingConstantLowerBound

/-!
# Checking the Mayer–Roepstorff interval

The two bounds apply to the same supremum over holomorphic eigenfunctions. In particular this
supremum is strictly positive, ruling out the empty-set convention in its definition.
-/

open MathlibExt.Analysis.WirsingConstant MathlibExt.Analysis.WirsingConstantWanted

example : wirsingConstant ∈ Set.Icc (30366299 / 100000000 : ℝ) (30366327 / 100000000) :=
  ⟨mayerRoepstorffLowerBound_wanted, mayerRoepstorffUpperBound_wanted⟩

example : 0 < wirsingConstant :=
  lt_of_lt_of_le (by norm_num : (0 : ℝ) < 30366299 / 100000000) mayerRoepstorffLowerBound_wanted
