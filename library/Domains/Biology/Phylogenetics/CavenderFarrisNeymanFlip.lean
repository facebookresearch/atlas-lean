/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Flip probability of the two-state symmetric model

`cfnFlip w` is `(1 - e^{-w}) / 2`, the probability that the state flips along an edge of weight `w`
under the two-state symmetric (Cavender–Farris–Neyman) model.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

/-- Flip probability along an edge of weight `w` under the two-state symmetric
(Cavender–Farris–Neyman) model: `(1 - e^{-w}) / 2`. -/
noncomputable def cfnFlip (w : ℝ) : ℝ := (1 - Real.exp (-w)) / 2

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
