/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.BinaryReserveMerger
import Mathlib.Tactic

open MathlibExt.GameTheory.BinaryReserveMerger

example : saving (1 / 3) (2 / 3) (1 / 6) (1 / 2)=1 / 6 := by norm_num [saving]
