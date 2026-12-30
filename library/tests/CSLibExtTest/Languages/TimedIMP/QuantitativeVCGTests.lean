/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.TimedIMP.QuantitativeVCG
import Mathlib.Algebra.Order.Group.Nat

/-!
# Tests for quantitative verification conditions on integer-state IMP
-/

namespace Cslib.TimedIMP.QuantitativeHoare.Tests

-- The test and the postpotential both see the updated value. The branches cost one and two.
example :
    let C : ACmd := .seq (.assign "x" (.add (.var "x") (.const 1)))
      (.ite (.lt (.var "x") (.const 0)) .skip (.seq .skip .skip))
    let Q : Potential := fun s => ((-s "x").toNat : WithTop ℕ)
    C.pre Q (fun _ => -3) = 5 ∧ C.pre Q (fun _ => -1) = 4 := by
  simp [ACmd.pre]
  decide

-- This annotation pays for one assignment and a second guard test exactly when x is negative.
example :
    let b := BExp.lt (.var "x") (.const 0)
    let I : Potential := fun s => if s "x" < 0 then 2 else 0
    quantitativeHoareLogic.derivable (I + 1) (.while b (.assign "x" (.const 0))) 0 := by
  intro b I
  refine (derivable_iff_vc _ _ _).mpr ⟨.while I b (.assign "x" (.const 0)), rfl, ?_, le_rfl⟩
  refine ⟨?_, ?_, trivial⟩
  · intro s
    by_cases h : s "x" < 0 <;> simp [ACmd.pre, I, b, liftGuard, liftPred, h]
    exact (by decide : (1 : WithTop ℕ) + 1 ≤ 2)
  · intro s
    by_cases h : s "x" < 0 <;> simp [I, b, liftGuard, liftPred, h]

-- Every derivation for an immediately exiting loop pays for the guard, even after consequence.
example (P Q : Potential) (body : Cmd) (h : Derivable P (.while (.truth false) body) Q) :
    Q + 1 ≤ P := by
  obtain ⟨C, hC, hv, hp⟩ := (derivable_iff_vc _ _ _).mp h
  cases C <;> simp [ACmd.strip] at hC
  rename_i I b annotated
  obtain ⟨rfl, _⟩ := hC
  intro s
  have exit : Q s ≤ I s := by simpa [liftGuard, liftPred] using hv.2.1 s
  exact (add_le_add_left exit 1).trans (hp s)

-- The skip after the loop needs one unit at loop exit, not the final zero postpotential.
example : ¬ (ACmd.seq (.while 0 (.truth false) .skip) .skip).vc 0 := by
  intro h
  have exit := h.1.2.1 (fun _ => 0)
  simp [ACmd.pre, liftGuard, liftPred] at exit
  exact (by decide : (1 : WithTop ℕ) ≠ 0) exit

-- Verification checks the inner loop's body even when neither outer guard selects it.
example : ¬ (ACmd.ite (.truth false)
    (.while 0 (.truth false) (.while 0 (.truth true) .skip)) .skip).vc 0 := by
  intro h
  have step := h.1.2.2.1 (fun _ => 0)
  simp [ACmd.pre, liftGuard, liftPred] at step
  exact (by decide : (1 : WithTop ℕ) ≠ 0) step

-- Infinite loop annotations are allowed, including for an always-true guard.
example (Q : Potential) : Derivable (fun _ => ⊤) (.while (.truth true) .skip) Q := by
  refine (derivable_iff_vc _ _ _).mpr ⟨.while (fun _ => ⊤) (.truth true) .skip, rfl, ?_,
    fun _ => le_top⟩
  simp [ACmd.vc, Pi.le_def]

end Cslib.TimedIMP.QuantitativeHoare.Tests
