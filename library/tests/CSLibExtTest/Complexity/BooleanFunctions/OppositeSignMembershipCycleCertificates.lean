/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.OppositeSignMembershipCycleCertificates
public meta import CSLibExt.Complexity.BooleanFunctions.OppositeSignMembershipCycleCertificates

import Mathlib.Tactic
open SignAudit Equiv

example : bill (fun _ : Unit => false) (fun _ => true) (fun _ => 3) (fun _ => 7)
    (Equiv.refl Bool) (fun _ => true) = 7 := by decide
example : bill (fun _ : Unit => true) (fun _ => true) (fun _ => 3) (fun _ => 7)
    (Equiv.refl Bool) (fun _ => false) = 3 := by decide
example : (finRotate 6).sign ≠ 1 := (large 2).1
