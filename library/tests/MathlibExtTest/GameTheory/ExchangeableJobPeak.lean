/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.ExchangeableJobPeak
import Mathlib.Tactic

open MathlibExt.GameTheory.ExchangeableJobPeak

example : advantage 3 [2, 1, 0] = 0 := by norm_num [advantage]
