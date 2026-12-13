/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TimingPrivatePairSamplerIncompatibleDeadlines
meta import CSLibExt.Algorithms.Lean.Probability.TimingPrivatePairSamplerIncompatibleDeadlines

import Mathlib.Tactic
open PrivateDeadline

example : stocks ([Root.pay true] : List (Root Bool)) =
    (↑[true],↑[true,true],↑[true,true,true,true]) := rfl

private def firstPlan : List (Root (Fin 4 × Fin 4)) :=
  [.pay (0,3),
   .pay (1,1),
   .pay (2,2),
   .pay (3,0),
   .bit (.bit (0,0) (0,0)) (.bit (0,1) (0,2)),
   .bit (.bit (1,0) (1,0)) (.bit (1,1) (1,2)),
   .bit (.bit (2,2) (2,2)) (.bit (2,3) (2,3)),
   .bit (.bit (3,1) (3,1)) (.bit (3,3) (3,3))]

private def laterPlan : List (Root (Fin 4 × Fin 4)) :=
  [.bit (.pay (0,0)) (.pay (1,1)),
   .bit (.pay (2,2)) (.pay (3,3)),
   .bit (.pay (0,3)) (.pay (1,0)),
   .bit (.pay (2,2)) (.pay (3,1)),
   .bit (.pay (0,3)) (.pay (1,1)),
   .bit (.pay (2,2)) (.pay (3,0)),
   .bit (.bit (0,1) (0,2)) (.bit (1,1) (1,2)),
   .bit (.bit (2,3) (2,3)) (.bit (3,0) (3,0))]

example : privateAt 1 (stocks firstPlan).1 ∧ privateAt 2 (stocks firstPlan).2.1 := by
  unfold privateAt; decide
example : privateAt 0 (stocks laterPlan).1 ∧ privateAt 3 (stocks laterPlan).2.1 := by
  unfold privateAt; decide
example : (stocks firstPlan).2.2 = (stocks laterPlan).2.2 := by decide
