/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.LosingTicketOdds
import Mathlib.Tactic

open MathlibExt.GameTheory.LosingTicketOdds

example : net 3 (1 / 2) 1 1=3 / 4 := by norm_num [net]
