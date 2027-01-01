/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.SuffixHitInventoryInversion
public meta import MathlibExt.Combinatorics.Words.SuffixHitInventoryInversion

open SuffixLedger
private def t (i : Fin 3) : List Nat := if i=0 then [1,0] else [0]
#guard hits t [0] == 3
#guard hits t [1,0] == 1
#guard hits t [] == 3
private def dict : Finset (List Nat) := {[],[0],[1,0],[2,1,0],[3,0]}
example : Child dict [0] [1,0] := by unfold Child; decide
example : ¬Child dict [0] [2,1,0] := by unfold Child; decide
