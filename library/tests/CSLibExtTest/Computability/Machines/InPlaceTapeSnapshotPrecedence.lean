/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.InPlaceTapeSnapshotPrecedence
public meta import CSLibExt.Computability.Machines.InPlaceTapeSnapshotPrecedence

open SnapshotOrder
private def reads (i : Bool) : Finset Bool := {(!i)}
private def op (i : Bool) (s : reads i → Bool) := s ⟨!i,by simp [reads]⟩
#guard state reads Bool.toNat ∅ op id 2 true == true
#guard state reads Bool.toNat {false} op id 2 true == false
