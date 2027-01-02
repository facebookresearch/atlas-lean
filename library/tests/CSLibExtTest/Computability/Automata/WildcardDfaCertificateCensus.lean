/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.WildcardDfaCertificateCensus
public meta import CSLibExt.Computability.Automata.WildcardDfaCertificateCensus

open MaskCert
private def M : DFA Bool Bool := ⟨fun q a => q || a,false,{true}⟩
private instance : DecidablePred (· ∈ M.accept) := fun q => inferInstanceAs (Decidable (q=true))
#guard ways M [true,false,true] {false} 1 == 2
#guard ways M [true,false,true] {false} 0 == 0
#guard ways M [] {true} 0 == 1
