/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.TwoWordReductions
import CSLibExt.Computability.Complexity.BoolClosure

/-! # Representative words and trivial-target tests -/

namespace CSLibExtTest.TwoWordReductions

open Cslib.Complexity
open MetaMathlibExt.ComplexityTheory (isPolyTime_dup isPolyTime_heads)

private def firstBit : DecisionProblem := fun w => w.headD false

private theorem firstBit_in_P : firstBit ∈ P :=
  isPolyTime_dup.comp (isPolyTime_heads fun a _ => a)

-- No complexity assumption on the target; the empty output can be the chosen yes word.
example (B : DecisionProblem) (yesB : B [] = true) (noB : B [true, false] = false) :
    IsPolyTime (fun x => if firstBit x then [] else [true, false]) ∧
      ∀ x, firstBit x = B (if firstBit x then [] else [true, false]) :=
  two_word_reduction firstBit_in_P yesB noB

-- A genuinely two-valued source cannot reduce to either constant target.
example :
    ¬ PolyManyOneRed (fun x => x.headD false) (fun _ => false) := by
  rintro ⟨_, _, h⟩
  exact Bool.false_ne_true (h [true]).symm

example : ¬ PolyManyOneRed firstBit (fun _ => true) := by
  rintro ⟨_, _, h⟩
  exact Bool.false_ne_true (h [])

example (A : DecisionProblem) : PolyManyOneRed A firstBit ↔ A ∈ P := by
  apply polyManyOneRed_iff_mem_P_of_nontrivial firstBit_in_P
  · intro h
    exact Bool.false_ne_true (congrFun h [true]).symm
  · intro h
    exact Bool.false_ne_true (congrFun h [])

end CSLibExtTest.TwoWordReductions
