/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.Filtration

/-!
# Tests for the Fischer–Ladner filtration

On two worlds the closure of falsity identifies both worlds. A test in the quotient can then
succeed at the class of `false` using atom truth at `true`, and an atomic edge uses any pair of
representatives of its endpoints.
-/

set_option autoImplicit false

open Cslib.PDL Cslib.PDL.NonstandardInterpretationWanted

namespace CSLibExtTest.Logics.PDL.Filtration

variable [DecidableEq (Formula Unit Unit)]
  (truth : Formula Unit Unit → Set Bool) (rel : Program Unit Unit → Bool → Bool → Prop)
  (hN : (nonstandardInterpretation Bool Unit Unit).1 truth rel)

include hN in
private theorem classes_eq :
    Quotient.mk (filtrationSetoid truth .bot) false =
      Quotient.mk (filtrationSetoid truth .bot) true := by
  apply Quotient.sound
  intro ψ hψ
  have hFL : fischerLadnerClosure.1 (Formula.bot : Formula Unit Unit) = {.bot} := rfl
  rw [hFL, Finset.mem_singleton] at hψ
  subst ψ
  have hBot := (((nonstandardInterpretation Bool Unit Unit).2 truth rel).mp hN).1
  simp only [hBot, Set.mem_empty_iff_false]

example (hp : true ∈ truth (.atom ())) :
    ProgRel (filtration truth rel hN .bot).1 (.test (.atom ()))
      (Quotient.mk _ false) (Quotient.mk _ false) :=
  ⟨rfl, ⟨true, (classes_eq truth rel hN).symm, hp⟩⟩

example (hEdge : rel (.atomic ()) true false) :
    ProgRel (filtration truth rel hN .bot).1 (.atomic ())
      (Quotient.mk _ false) (Quotient.mk _ true) :=
  (filtration truth rel hN .bot).2.2 _ _ _ |>.2
    ⟨true, false, (classes_eq truth rel hN).symm, classes_eq truth rel hN, hEdge⟩

end CSLibExtTest.Logics.PDL.Filtration
