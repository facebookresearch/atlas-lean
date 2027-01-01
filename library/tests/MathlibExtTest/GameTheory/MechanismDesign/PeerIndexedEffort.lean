/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PeerIndexedEffort
import Mathlib.Tactic

open MathlibExt.GameTheory.PeerIndexedEffort

example : risk 2 1 1 (-2) = 1 := by norm_num [risk]
