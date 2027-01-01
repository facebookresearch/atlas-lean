/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.SharedCoinPolicyAttainment
public meta import CSLibExt.Algorithms.Lean.Probability.SharedCoinPolicyAttainment

open SharedBias
private def tree : Tree Unit := .ask () (.ask () (.stop 0) (.stop 1)) (.stop 0)
#guard (needs (1/4) (3/4) tree).1 == {()}
#guard (needs (1/4) (3/4) tree).2 == {()}
#guard deficit (1/4) (3/4) (fun _ => 1/2) tree == 5/16
private def splitTree : Tree Bool := .ask false (.ask true (.stop 0) (.stop 1)) (.stop 0)
#guard value (fun i => if i then 3/4 else 1/4) splitTree == upper (1/4) (3/4) splitTree
#guard deficit (1/4) (3/4) (fun i => if i then 3/4 else 1/4) splitTree == 0
