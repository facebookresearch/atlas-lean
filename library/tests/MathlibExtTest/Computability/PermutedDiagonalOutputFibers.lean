/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.PermutedDiagonalOutputFibers
public meta import MathlibExt.Computability.PermutedDiagonalOutputFibers

open DiagonalFibers
private def t (a i : Bool) := a && i
#guard output t (Equiv.refl _) false
#guard !(output t (Equiv.refl _) true)
#guard output t (Equiv.swap false true) true
