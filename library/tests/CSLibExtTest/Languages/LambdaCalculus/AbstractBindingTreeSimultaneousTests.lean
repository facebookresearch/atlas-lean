/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LambdaCalculus.AbstractBindingTreeSimultaneous
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for abstraction and simultaneous substitution on abstract binding trees

The signature has one operator with one argument, which binds two variables. The tests use trees
with a surrounding slot, where the shifts of the slots matter.
-/

namespace Cslib.Languages.AbstractBindingTree.SimultaneousTests

private abbrev Tree := AbstractBindingTree (Op := Unit) (fun _ => 1) (fun _ _ => 2) ℕ

private def bind {n : ℕ} (t : Tree (2 + n)) : Tree n := .op () fun _ => t

private def two : Fin 2 ↪ ℕ := Fin.valEmbedding

-- The new slots come first, in the order of the names; the surrounding slot moves past them.
example : abstractNames two (.fvar 0 : Tree 1) = .bvar 0 := rfl

example : abstractNames two (.fvar 1 : Tree 1) = .bvar 1 := rfl

example : abstractNames two (.fvar 2 : Tree 1) = .fvar 2 := rfl

example : abstractNames two (.bvar 0 : Tree 1) = .bvar 2 := rfl

-- Under an operator, the slots of the abstraction come after those of the operator.
example : abstractNames two (bind (.fvar 1) : Tree 1) = bind (.bvar 3) := rfl

-- Instantiation fills the first slots, here `1`, which is slot `3` under the operator, with a
-- surrounding slot shifted as well, and moves the other slots down.
example : instantiate (k := 2) (n := 1) (bind (.bvar 3) : Tree 3) ![.fvar 7, .bvar 0] =
    bind (.bvar 2) := rfl

example : instantiate (k := 2) (n := 1) (.bvar 2 : Tree 3) ![.fvar 7, .fvar 8] = .bvar 0 := rfl

-- A surrounding slot in a replacement is shifted past the slots of the operator.
example : substNames two ![.bvar 0, .fvar 0] (bind (.fvar 0) : Tree 1) = bind (.bvar 2) := rfl

example : substNames two ![.bvar 0, .fvar 0] (bind (.fvar 1) : Tree 1) = bind (.fvar 0) := rfl

example : (bind (.fvar 5) : Tree 1)[5 := (.bvar 0 : Tree 1)] = bind (.bvar 2) :=
  subst_eq_substNames ..

-- The freshness condition for changing bound names is needed: `1` is free in the body.
example : abstractNames (singleName 1) (substNames (singleName 0) ![.fvar 1] (bind (.fvar 1))) ≠
    abstractNames (singleName 0) (bind (.fvar 1) : Tree 0) := by
  intro h
  exact nomatch show (.bvar 2 : Tree 3) = .fvar 1 from
    congrFun (eq_of_heq (op.inj h).2) (0 : Fin 1)

-- With infinitely many names, the body of an operator is an abstraction over some names.
example (t : Tree 2) : ∃ (xs : Fin 2 ↪ ℕ) (s : Tree 0), op () (fun _ => abstractNames xs s) =
    (bind t : Tree 0) := by
  obtain ⟨xs, s, h⟩ := exists_abstractNames_eq (k := 2) (n := 0) t
  exact ⟨xs, s, congrArg (op ()) (funext fun _ => h)⟩

end Cslib.Languages.AbstractBindingTree.SimultaneousTests
