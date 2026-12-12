/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.PairedTraversalUnaryAmbiguity
public meta import CSLibExt.Computability.Languages.PairedTraversalUnaryAmbiguity

open TraversalSide
open Cslib.Algorithms.Lean.MetricTSP (Forest)
open Cslib.Algorithms.Lean.MetricTSP.Forest (preorder)
private def chain : Forest Nat := .cons 0 (.cons 1 .nil .nil) .nil
#guard preorder chain == [0,1]
#guard post chain == [1,0]
#guard unary chain == 1
