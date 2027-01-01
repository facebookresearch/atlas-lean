/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.SingleSpliceFixedClockBillCertificates
public meta import CSLibExt.Computability.Automata.SingleSpliceFixedClockBillCertificates

import Mathlib.Tactic
open SpliceClock
example : birkhoffSum (fun x : Nat => x+1) (fun x => (x : ℤ)-4) 4 2 = -2 ∧
    bill (fun x : Nat => (x : ℤ)-4) (fun t => 2+t) 4 = -2 := by decide
