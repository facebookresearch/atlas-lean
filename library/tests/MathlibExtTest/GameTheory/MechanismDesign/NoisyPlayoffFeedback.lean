/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.NoisyPlayoffFeedback
import Mathlib.Tactic

open MathlibExt.GameTheory.NoisyPlayoffFeedback

example : win (1 / 6) 0 (1 / 6) 0 (1 / 6)=17 / 216 := by norm_num [win]
