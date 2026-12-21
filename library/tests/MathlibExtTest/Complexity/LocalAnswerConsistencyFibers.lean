/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.LocalAnswerConsistencyFibers
public meta import MathlibExt.Complexity.LocalAnswerConsistencyFibers

open AnswerFiber
example : ¬ Function.FactorsThrough id (fun _ : Bool => ()) := by
  intro h; exact Bool.noConfusion (@h true false rfl)
example : Function.FactorsThrough (fun _ => false) (fun _ : Bool => ()) := fun _ _ _ => rfl
example := count (fun _ : Bool => (0:Fin 3)) (fun b => b true=true)
