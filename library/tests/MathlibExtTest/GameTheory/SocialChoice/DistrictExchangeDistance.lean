/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.DistrictExchangeDistance
import Mathlib.Tactic

open MathlibExt.GameTheory.DistrictExchangeDistance

example : moves (fun i : Fin 2 => if i=0 then -3 else 3)=3 := by decide
