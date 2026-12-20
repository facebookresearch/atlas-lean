/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.HiddenHubExcursionCalibration
import Mathlib.Tactic

/-! # Inverting short excursions through a hidden hub

Source: Salil P. Vadhan, *Pseudorandomness*, published December 2012 version,
§2.4.2, Definition 2.48, p. 35, defines a graph hitting time; p. 36 describes the matrix of
one-step transitions. Given a visible row that enters the hub, recovery from the direct rows
and the length-zero excursion table, and the formula for all longer tables, are proved here.
<https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf> -/

open MathlibExt.Probability.HiddenHubExcursionCalibration
namespace HiddenHubExcursionCalibrationTest
-- One hidden hold halves a route with entrance and exit probabilities one quarter and one half.
example : excursion (fun _ : Unit ↦ 1/4) (fun _ ↦ 1/2) (1/2) 1 () ()=1/16 := by norm_num [excursion]
end HiddenHubExcursionCalibrationTest
