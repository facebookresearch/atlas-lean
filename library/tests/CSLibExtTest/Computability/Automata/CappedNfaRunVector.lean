/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.CappedNfaRunVector
public meta import CSLibExt.Computability.Automata.CappedNfaRunVector

open RunThreshold
private def m : NFA Bool Bool := ⟨fun _ _ => Set.univ,{true},Set.univ⟩
private instance (p a : Bool) : DecidablePred (· ∈ m.step p a) := fun _ => isTrue trivial
private def d := machine m (fun _ => 1) Finset.univ 3 3
#guard (d.eval [false,false] true).val == 3
#guard (push m (push m (fun _ => 1) false) false true) == 4
