/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.UnknownLeadDuplicationInPanels
import Mathlib.Tactic

/-! # Heterogeneous lead duplication in three-seat majorities

Vadhan repeats independent decisions and takes their majority. Here the named lead can take over
the panel at an unknown lead-specific rate.

Source: [Salil P. Vadhan, *Pseudorandomness* (§2.2.3, independent majority repetitions, pp.
22–23)][vadhan2012pseudorandomness]. -/

namespace UnknownLeadDuplicationInPanelsTest
open MathlibExt.Probability.UnknownLeadDuplicationInPanels

example : readout (1/2) (-1/2) (1/2) (1/4)=13/32 := by norm_num [readout]

end UnknownLeadDuplicationInPanelsTest
