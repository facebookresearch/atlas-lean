/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SymmetricLayerBlockSensitivity
public meta import CSLibExt.Complexity.BooleanFunctions.SymmetricLayerBlockSensitivity

open LayerPacking
#guard flip ({0,1,2} : Finset Nat) {0,1,4} == {2,4}
#guard flip ({0} : Finset Nat) {0,1} == {1}
private def S : Finset (Fin 6) := {0,1,2}
private def f (i : Nat) := decide (2 ≤ i ∧ i ≤ 4)
#guard f S.card != f (flip S {0,1}).card
#guard f S.card != f (flip S {3,4}).card
#guard f S.card == f (flip S {0,3}).card
