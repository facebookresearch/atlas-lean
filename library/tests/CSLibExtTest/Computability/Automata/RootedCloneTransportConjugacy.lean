/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.RootedCloneTransportConjugacy
public meta import CSLibExt.Computability.Automata.RootedCloneTransportConjugacy

open CloneGauge
example : travel (fun q (_ : Bool) => q) (fun _ _ => (1 : Equiv.Perm Bool)) () [true,false]=1 := by
  simp [travel]
