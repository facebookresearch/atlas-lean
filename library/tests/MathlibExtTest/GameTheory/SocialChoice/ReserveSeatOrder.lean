/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.ReserveSeatOrder
import Mathlib.Tactic

open MathlibExt.GameTheory.ReserveSeatOrder

example : available (fun i => min i 3) 2 6 = 4 := by decide
