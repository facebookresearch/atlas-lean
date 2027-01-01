/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Transducers.AlphabeticMorphism
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Tests for alphabetic morphisms
-/

set_option autoImplicit false

open Cslib.Automata

namespace CSLibExtTest.Computability.Automata.Transducers.AlphabeticMorphism

/-- A letter-to-letter morphism is alphabetic. -/
example : IsAlphabetic (FreeMonoid.map (Fin.castSucc : Fin 2 → Fin 3)) := fun c => by simp

/-- Erasing every letter is alphabetic. -/
example : IsAlphabetic (1 : FreeMonoid (Fin 2) →* FreeMonoid (Fin 3)) := fun c => by simp

/-- Doubling every letter is not alphabetic. -/
example : ¬IsAlphabetic (FreeMonoid.lift fun c : Fin 2 => FreeMonoid.of c * FreeMonoid.of c) :=
  fun h => by simpa using h 0

end CSLibExtTest.Computability.Automata.Transducers.AlphabeticMorphism
