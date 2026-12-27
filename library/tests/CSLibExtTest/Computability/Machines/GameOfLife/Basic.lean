/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.GameOfLife.Locality

/-!
# Checks for the infinite-plane Game of Life foundations

The examples exercise birth, survival and overpopulation in the finite Boolean local rule.
The axiom reports cover the cellular-automaton bridge, translation invariance and independent
evolution of both two components and arbitrary indexed families.
-/

open Cslib.Computability.GameOfLife

/-- A dead cell with three live neighbors is born. -/
example : localRule ![false, true, true, true, false, false, false, false, false] = true := by
  decide

/-- A live cell with two live neighbors survives. -/
example : localRule ![true, true, true, false, false, false, false, false, false] = true := by
  decide

/-- A live cell with four live neighbors dies from overpopulation. -/
example : localRule ![true, true, true, true, true, false, false, false, false] = false := by
  decide

#print axioms Cslib.Computability.GameOfLife.alive_globalTrans
#print axioms Cslib.Computability.GameOfLife.translate_eq_vadd
#print axioms Cslib.Computability.GameOfLife.step_translate
#print axioms Cslib.Computability.GameOfLife.step_union_of_disjoint_influence
#print axioms Cslib.Computability.GameOfLife.step_iUnion_of_pairwise_disjoint_influence
