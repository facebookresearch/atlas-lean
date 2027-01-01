/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.TimedIMP.DefiniteInitialization

namespace Cslib.TimedIMP.Tests

private def sum : AExp := .add (.var "x") (.const (-5))
private def guardExp : BExp := .lt sum (.const (-3))
private def testExp : BExp :=
  .and (.truth false) (.not (.lt sum (.add (.var "y") (.var "x"))))

example : testExp.InInitFragment :=
  .and (.truth _) (.not (.lt (.add (.var _) (.const _)) (.add (.var _) (.var _))))

example : Cmd.InInitFragment
    (Cmd.seq (.assign "y" sum) (.ite guardExp (.while (.truth false) .skip) .skip)) :=
  .seq (.assign _ (.add (.var _) (.const _)))
    (.ite (.lt (.add (.var _) (.const _)) (.const _)) (.while (.truth _) .skip) .skip)

example : ¬ (Cmd.assign "z" (.add (.var "x") (.mul (.const 1) sum))).InInitFragment := by
  intro h
  cases h with
  | assign _ ha =>
    cases ha with
    | add _ hm => cases hm

example : ¬ (BExp.lt sum (.div (.const 1) (.var "z"))).InInitFragment := by
  intro h
  cases h with
  | lt _ hd => cases hd

example : sum.eval (fun _ => 2) = -3 := by
  simp only [sum, AExp.eval_add, AExp.eval_var, AExp.eval_const]
  decide

example : guardExp.eval (fun _ => 1) = true := by
  simp only [guardExp, sum, BExp.eval_lt, AExp.eval_add, AExp.eval_var, AExp.eval_const]
  decide

example : guardExp.eval (fun _ => 2) = false := by
  simp only [guardExp, sum, BExp.eval_lt, AExp.eval_add, AExp.eval_var, AExp.eval_const]
  decide

example : sum.vars = {"x"} := by decide
example : testExp.vars = {"x", "y"} := by decide

example : IMP.AExp.Occurs 0 (sum.occurrenceTree (fun _ => 0)) :=
  (sum.occurs_iff_mem_image_vars _ _).mpr (by decide)

example : IMP.BExp.Occurs 1 (testExp.occurrenceTree (fun x => if x = "y" then 1 else 0)) :=
  (testExp.occurs_iff_mem_image_vars _ _).mpr (by decide)

end Cslib.TimedIMP.Tests
