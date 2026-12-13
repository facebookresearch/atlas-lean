/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.BooleanFunctions.AgreementTriplePanelsForHiddenPairings
public meta import CSLibExt.Complexity.BooleanFunctions.AgreementTriplePanelsForHiddenPairings

import Mathlib.Tactic
open PairingPanels Finset

private def twin (p : Fin 4 × Bool) := (p.1,!p.2)
example : pairing twin := by
  constructor <;> rintro ⟨i,b⟩ <;> cases b <;> simp [twin]
example : hit twin ({(0,false),(0,true),(3,true)} : Finset (Fin 4 × Bool)) :=
  ⟨(0,false),by decide,by decide⟩
