/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.CooperativeGames.TwoClauseCashoutReserve
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoClauseCashoutReserve

example : accept 2 2 5 2 ∧ ¬accept 2 2 4 1 := by norm_num [accept]
