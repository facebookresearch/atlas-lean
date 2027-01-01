/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.FirstOrder.Spector

/-!
# Tests for Spector's Hilbert system
-/

@[expose] public section

set_option autoImplicit false

open FirstOrder Cslib.Logic.FOL.Spector

namespace CSLibExtTest.Logics.FirstOrder.Spector

private def L : Language.{0, 0} where
  Functions _ := Empty
  Relations _ := Unit

private def atom {n : ℕ} (x : ℕ ⊕ Fin n) : Formula L n :=
  .rel (k := 1) () fun _ => .var x

private def A : Formula L 0 := .ex (.imp (atom (.inl 7)) (atom (.inr 0)))

private def B : Formula L 0 := atom (.inl 0)

-- The inner variable moves to level one when the outer level is added.
example : A.bind 7 = .ex (.imp (atom (.inr 0)) (atom (.inr 1))) := rfl

-- The free variable numbered zero remains distinct from bound level zero.
example : A.subst 7 (.var 0) = .ex (.imp (atom (.inl 0)) (atom (.inr 0))) := rfl

example : A.toBoundedFormula.freeVarFinset = {7} := by decide

example : (A.subst 7 (.var 0)).toBoundedFormula.freeVarFinset = {0} := by decide

-- Both the unused assumption and the theory axiom contain free occurrences of 7.
example : Derivable {B.imp A} {A} (B.imp (A.bind 7).all) :=
  .q1 (by decide) (.theory rfl)

example : Derivable {A.imp B} {A} ((A.bind 7).ex.imp B) :=
  .q4 (by decide) (.theory rfl)

-- A permitted assumption remains available in the premise.
example : Derivable ∅ {B.imp B} (B.imp (B.bind 7).all) :=
  .q1 (by decide) (.assumption ⟨rfl, by decide⟩)

example : Derivable ∅ ∅ ((A.bind 7).all.imp (A.bind 7).ex) :=
  .pl3 (.q2 7 A (.var 0)) (.q3 7 A (.var 0))

example : Derivable ∅ {A} A := .pl2 (.assumption rfl) .pl1

example : Derivable ∅ ∅ ((A.and B).imp (B.and A)) := .pl6 .pl4b .pl4a

example : Derivable ∅ ∅ ((A.or B).imp (B.or A)) := .pl5 .pl4d .pl4c

example : Derivable ∅ ∅ ((A.and B).imp A) := .pl8 (.pl7 .pl4a)

example : Derivable ∅ ∅ (.imp .falsum A) := .pl9

end CSLibExtTest.Logics.FirstOrder.Spector
