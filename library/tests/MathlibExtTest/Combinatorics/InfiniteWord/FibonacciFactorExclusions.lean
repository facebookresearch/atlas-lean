/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.InfiniteWord.FibonacciFactorExclusions
public meta import MathlibExt.Combinatorics.InfiniteWord.FibonacciFactorExclusions

open FibExclusions MetaMathlibExt
#guard ericksonFibWord 0 == [false]
#guard ericksonFibWord 4 == [false,true,true,false,true]
example : [false,true,false,true] <:+: ericksonFibWord 6 := by decide
example (n : Nat) : ¬[true,true,false,true,true,false,true,true] <:+: ericksonFibWord n :=
  (exclusions n).1 _ (by simp)
