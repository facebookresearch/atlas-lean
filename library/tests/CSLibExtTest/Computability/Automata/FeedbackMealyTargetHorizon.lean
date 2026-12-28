/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.FeedbackMealyTargetHorizon
public meta import CSLibExt.Computability.Automata.FeedbackMealyTargetHorizon

open MealyPlan
private def δ (q a : Bool) := q && !a
private def obs (q _ : Bool) := q
#guard (winning δ obs {false} 0).card == 2
#guard (winning δ obs {false} 1).card == 4
#guard after δ obs {true} false false == ∅
