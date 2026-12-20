/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.SimpleExistence

@[expose] public section

/-!
# Tests for the existence of a simple set

A simple set is recursively enumerable, is not computable, and has an immune (hence
non-recursively-enumerable) complement.
-/

set_option autoImplicit false

open Cslib.Decidability

namespace CSLibExtTest.Computability.Decidability

-- Some simple set exists, and it is recursively enumerable.
example : ∃ P : ℕ → Prop, REPred P :=
  let ⟨P, hP⟩ := Cslib.SimpleSetExistenceWanted.simple_exists
  ⟨P, simple_re hP⟩

-- A simple set is not computable.
example : ∃ P : ℕ → Prop, ¬ ComputablePred P :=
  let ⟨P, hP⟩ := Cslib.SimpleSetExistenceWanted.simple_exists
  ⟨P, simple_not_computable hP⟩

-- The complement of a simple set is infinite.
example : ∃ P : ℕ → Prop, Set.Infinite {n | ¬ P n} :=
  let ⟨P, hP⟩ := Cslib.SimpleSetExistenceWanted.simple_exists
  ⟨P, (simple_complement_immune hP).1⟩

end CSLibExtTest.Computability.Decidability
