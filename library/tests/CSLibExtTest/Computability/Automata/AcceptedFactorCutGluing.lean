/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.AcceptedFactorCutGluing
public meta import CSLibExt.Computability.Automata.AcceptedFactorCutGluing

open FactorCuts
private def M : DFA Bool Bool := ⟨fun s a => xor s a,false,{true}⟩
example : M.eval [true,false]=true := by decide
example : Legal M [true,false,true] {0,2,3} := by
  intro a am b bm h no; simp at am bm; rcases am with rfl|rfl|rfl <;> rcases bm with rfl|rfl|rfl <;>
    first | omega | exact (show M.eval _=true by decide) | exact (no 2 (by decide) (by decide)).elim
