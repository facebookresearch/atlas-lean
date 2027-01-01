/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Decidability.TwoRegisterMinsky

/-! # Tests for two-register Minsky programs -/

open Cslib.Decidability.Minsky

namespace TwoRegisterMinskyTest

private def cfg (pc m n : ℕ) : Configuration :=
  ⟨⟨pc, fun r => if r = 0 then m else if r = 1 then n else 0⟩, by
    intro r hr
    simp [show r ≠ 0 by omega, show r ≠ 1 by omega]⟩

-- At label 4 increment the first register, then drain the second at label 9 and exit at 12.
private def program : Program :=
  ⟨Finset.cons (4, .inc 0, 9) {(9, .jz 1 12, 9)} (by simp), by simp⟩

-- Both outcomes of the same test occur in this run. The positive branch also decrements.
example : twoRegisterProgramReachability.val.2 program (cfg 4 6 1) (cfg 12 7 0) := by
  have inc : Step program (cfg 4 6 1) (cfg 9 7 1) := by
    refine Or.inl ⟨0, 9, by simp [program, cfg], rfl, ?_⟩
    funext r
    by_cases h : r = 0 <;> simp [cfg, Function.update_apply, h]
  have dec : Step program (cfg 9 7 1) (cfg 9 7 0) := by
    refine Or.inr ⟨1, 9, 12, by simp [program, cfg], ?_⟩
    rw [ite_eq_right (by decide)]
    refine ⟨rfl, ?_⟩
    funext r
    by_cases h : r = 1 <;> simp [cfg, Function.update_apply, h]
  have jump : Step program (cfg 9 7 0) (cfg 12 7 0) :=
    Or.inr ⟨1, 9, 12, by simp [program, cfg], by simp [cfg]⟩
  exact ((Relation.ReflTransGen.single inc).tail dec).tail jump

-- No instruction means no step, not even a self-loop. The empty run is still available.
example (b : Configuration) : ¬ twoRegisterProgramReachability.val.1 program (cfg 12 7 0) b := by
  change ¬ Step program (cfg 12 7 0) b
  simp [Step, program, cfg]

example (P : Program) (a : Configuration) : Reaches P a a := Relation.ReflTransGen.refl

end TwoRegisterMinskyTest
