/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.SingleSensitiveAxisProductRigidity
public meta import CSLibExt.Complexity.BooleanFunctions.SingleSensitiveAxisProductRigidity

open AxisRigid
example : Sensitive (fun x : Bool → Nat => x true) (fun _ => 0) true := ⟨1,by decide⟩
example : ¬Sensitive (fun x : Bool → Nat => x true) (fun _ => 0) false := by
  rintro ⟨v,h⟩; exact h (by simp)
