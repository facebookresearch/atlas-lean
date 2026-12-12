/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Streaming.StochasticCounterRegisterMerging
public meta import CSLibExt.Algorithms.Lean.Streaming.StochasticCounterRegisterMerging

open CountMerge
private def p (i : Nat) : Rat := (1/2)^i
#guard replay p 0 1 (fun i => i) 0 == 1
#guard replay p 0 1 (fun i => i) 1 == 3/2
#guard replay p 0 2 (fun i => if i=2 then 1 else 0) 0 == 1
private def top (i : Nat) : Rat := if i=3 then 1 else 0
#guard (step p)^[3] top 0 == 1/8
#guard step p (fun i => (step p)^[2] (fun y => replay p 0 y top i) 0) 0 == 1/8
