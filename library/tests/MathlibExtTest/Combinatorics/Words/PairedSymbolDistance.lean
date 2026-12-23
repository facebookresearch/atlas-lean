/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.PairedSymbolDistance
public meta import MathlibExt.Combinatorics.Words.PairedSymbolDistance

open PairedDistance
private def a : Fin 3 → Bool × Bool := fun _ => (false,false)
private def b (i : Fin 3) := (i != 2,i == 0)
#guard counts a b == (3,2)
#guard counts b b == (0,0)
example := distortion a b
