/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.ReversibleAlphabetSupportCensus
public meta import CSLibExt.Computability.Automata.ReversibleAlphabetSupportCensus

open PermMenu Finset
example : menu (fun _ : Unit => Equiv.refl Bool)={(false,false),(true,true)} := by decide
example : menu (fun i : Fin 0 => Fin.elim0 i : Fin 0 → Equiv.Perm Bool)=∅ := by decide
