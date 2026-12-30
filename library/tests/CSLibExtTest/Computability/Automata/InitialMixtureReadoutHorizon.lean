/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.InitialMixtureReadoutHorizon
public meta import CSLibExt.Computability.Automata.InitialMixtureReadoutHorizon

open MixtureRead
example : vector (fun s (_ : Unit) => !s) (fun s => if s then 1 else 0) [(),()] true=1 := rfl
