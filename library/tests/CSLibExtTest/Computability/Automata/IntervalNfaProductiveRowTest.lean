/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.IntervalNfaProductiveRowTest
public meta import CSLibExt.Computability.Automata.IntervalNfaProductiveRowTest

open IntervalNfa
example : ¬({0,2} : Set (Fin 3)).OrdConnected := by
  intro g
  have h : (1 : Fin 3) ∈ ({0,2} : Set (Fin 3)) :=
    g.out (x := 0) (y := 2) (by decide) (by decide) ⟨by decide,by decide⟩
  exact (by decide : (1 : Fin 3) ∉ ({0,2} : Set (Fin 3))) h
private def M : NFA Unit (Fin 3) where
  step s _ := if s=0 then {2} else if s=2 then {0} else ∅
  start := Set.univ
  accept := Set.univ
example : Neighbors M () 0 2 := by
  refine ⟨by decide,⟨2,by simp [M]⟩,⟨0,by simp [M]⟩,?_⟩; intro j lo hi
  have e : j=1 := Fin.ext (by omega); subst j; rfl
