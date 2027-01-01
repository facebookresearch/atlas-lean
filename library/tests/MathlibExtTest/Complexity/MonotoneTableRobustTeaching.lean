/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Complexity.MonotoneTableRobustTeaching
public meta import MathlibExt.Complexity.MonotoneTableRobustTeaching
public meta import Mathlib.InformationTheory.Hamming

open BoundaryTeach
private def f (i : Fin 3) := decide (1 ≤ i.val)
example : Boundary f 1 := by unfold Boundary f; decide
example : Boundary f 0 := by unfold Boundary f; decide
example : ¬Boundary f 2 := by unfold Boundary f; decide
private def noisy (j : Fin 3) := decide (j.val=2)
#guard hammingDist (fun _ : Fin 3 => false) noisy == 1
#guard hammingDist (fun _ : Fin 3 => true) noisy == 2
