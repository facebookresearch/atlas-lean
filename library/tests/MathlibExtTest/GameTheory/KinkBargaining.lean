/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.KinkBargaining
import Mathlib.Tactic

open MathlibExt.GameTheory.KinkBargaining

example : share (3 / 4) (1 / 3) = 1 / 2 := by norm_num [share]
example : share (1 / 3) (1 / 5) = 2 / 3 := by norm_num [share]
example : share (1 / 4) (1 / 2) = 5 / 8 := by norm_num [share]
