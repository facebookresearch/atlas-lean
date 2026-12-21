/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.SystemsBiology.ComponentMassAction
import Mathlib.Tactic.NormNum

open SystemsBiology.LinearElimination

-- The nonnegative full fiber exists, while its strictly positive part is empty.
example : splitNetwork.massActionField (fun _ => 1) ![0,0,1] = 0 :=
  (arbitraryPartition_counterexample.2.2.2.2 0 0).2 ⟨rfl, rfl⟩

example (a b : ℝ) (ha : 0 < a) : splitNetwork.massActionField (fun _ => 1) ![a,b,1] ≠ 0 :=
  fun h => ha.ne' ((arbitraryPartition_counterexample.2.2.2.2 a b).1 h).1

-- In the one-way open block, the root is the auxiliary vertex and the real species is transient.
private def drain : Unit → Transfer Unit Bool := fun _ => ⟨false, true, 0, 0, 1⟩

example : (Transfer.component drain true none).HasRootedTree := by
  refine ⟨fun _ => true, ⟨rfl, fun _ => ⟨1, rfl⟩⟩, ?_⟩
  intro i hi
  cases i
  · norm_num [Transfer.component, drain]
  · exact False.elim (hi rfl)

-- In a closed one-vertex block the normalization alone fixes the concentration, even at total 0.
example (t : NNReal) (y : Unit → ℝ) (u : Unit → ℝ) :
    Transfer.Steady (C := Unit) (V := Unit) (R := Empty) Empty.elim () (some t) y u ↔
      u () = (t : ℝ) := by
  simp [Transfer.Steady,
    MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork.massActionField]
