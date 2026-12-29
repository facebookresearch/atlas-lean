/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.Algebraic.PermanentCircuitResidual
meta import CSLibExt.Complexity.Algebraic.PermanentCircuitResidual
import Mathlib.Tactic

open Cslib.Complexity.Algebraic Cslib.Complexity.Algebraic.PermanentCheck

private def entry : ArithmeticCircuit ℤ (Fin 1 × Fin 1) Unit where
  size := 0
  gate i := i.elim0
  output _ := .input (0,0)

-- Three gates: ad, bc and either their sum (permanent) or their difference (determinant).
private def two (positive : Bool) : ArithmeticCircuit ℤ (Fin 2 × Fin 2) Unit where
  size := 3
  gate i := if h : i.val = 2 then
    if positive then .add (.node ⟨0, by omega⟩) (.node ⟨1, by omega⟩)
    else .sub (.node ⟨0, by omega⟩) (.node ⟨1, by omega⟩)
    else if i.val = 0 then .mul (.input (0,0)) (.input (1,1))
    else .mul (.input (0,1)) (.input (1,0))
  output _ := .node 2

private def data (ij : Fin 2 × Fin 2) : ℤ := 1 + 2 * (ij.1.val : ℤ) + ij.2.val

#guard trial entry (two true) data = (0,8)
#guard trial entry (two false) data = (-12,8)
-- A diagonal input alone cannot distinguish the bad candidate from the correct one.
#guard trial entry (two false) (fun ij ↦ if ij.1 = ij.2 then 7 else 0) = (0,8)

private def zeroC (n : ℕ) : ArithmeticCircuit ℤ (Fin n × Fin n) Unit where
  size := 0
  gate i := i.elim0
  output _ := .constant 0

-- Without the order-one normalization even the all-zero candidate family is self-consistent.
#guard trial (zeroC 1) (zeroC 2) data = (0,5)
#guard (zeroC 1).evaluate (fun _ ↦ 3) () = 0

-- A failed numerical check, such as the off-diagonal witness above, always refutes
-- the formal zero identity. The converse is not valid at just one matrix.
example (x : (Fin 2 × Fin 2) → ℤ) (hw : (trial entry (two false) x).1 ≠ 0) :
    residual entry (two false) ≠ 0 := by
  intro hz
  have h := congrArg Prod.fst (trial_spec entry (two false) x)
  rw [hz, map_zero] at h
  exact hw h
