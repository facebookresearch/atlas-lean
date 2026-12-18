/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.NoncooperativeGames.TwoGapInspectionRoster
import Mathlib.Tactic

open MathlibExt.GameTheory.TwoGapInspectionRoster

example : escape (fun i => i % 2) 1 2=1 ∧ escape (fun i => i % 2) 1 1=0 := by decide
