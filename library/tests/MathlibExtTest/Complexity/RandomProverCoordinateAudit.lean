/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.RandomProverCoordinateAudit
public meta import MathlibExt.Complexity.RandomProverCoordinateAudit

open ProverAudit
private def ask (_ : Unit) (i : Bool) := i
private def test (_ : Unit) (a : Bool → Bool) := a false
#guard accept ask test (fun _ _ => true) (fun _ q => q) () true
#guard !(accept ask test (fun _ _ => true) (fun _ q => q) () false)
#guard !(accept ask test (fun _ _ => false) (fun _ q => q) () true)
