/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.ExpressionStackPeakOrder
public meta import CSLibExt.Computability.Machines.ExpressionStackPeakOrder

open ExprStack
private def t : Expr Nat := .bin false (.lit 8) (.bin false (.lit 5) (.lit 2))
#guard need t == 3
#guard need (arrange t) == 2
#guard run Nat.sub (code (arrange t)) ([9],0) == some ([5,9],3)
