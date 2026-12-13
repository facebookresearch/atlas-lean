/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.TapeLevelTurnForestCensus
public meta import CSLibExt.Computability.Machines.TapeLevelTurnForestCensus

import Mathlib.Tactic
open TurnForest
example : (tours [(3,2,3),(3,0,0)]).length=6 := by decide
example : (tours [(3,1,3),(3,0,0)]).length=3 := by decide
example : tours [(3,1,3),(2,0,0)]=[] := by decide
example : tours []=[PeakRounds.Forest.nil] := by decide
