/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.RAFSetsMaxRAF

/-! Tests for food closure, self-catalysis, cascading deletions and the empty system. -/

namespace CatalyticReactionSystemTest

-- Reaction 0 makes its own catalyst from food. Reaction 1 has food for a catalyst,
-- but needs its own unseeded product as a reactant: that cycle must not bootstrap itself.
private def mixed : CatalyticReactionSystem (Fin 3) Bool where
  food := {0}
  reactants r := if r then {2} else {0}
  products r := if r then {2} else {1}
  catalysts r := if r then {0} else {1}

example : mixed.foodClosure ∅ = {0} := by decide
example : mixed.foodClosure Finset.univ = {0, 1} := by decide
example : mixed.maxRAF = {false} := by decide
example : mixed.IsRAF {false} :=
  (mixed.isRAF_iff_prune_eq _).2 ⟨by decide, by decide⟩
example : ¬ mixed.IsRAF ∅ := fun h => Finset.not_nonempty_empty h.1

-- Each singleton has a food catalyst. They are distinct irreducible RAFs with the same maxRAF.
private def independent : CatalyticReactionSystem Bool Bool where
  food := {false}
  reactants _ := {false}
  products r := {r}
  catalysts _ := {false}

private theorem independent_singleton (r : Bool) : independent.IsIrreducibleRAF {r} := by
  have h : independent.IsRAF {r} := (independent.isRAF_iff_prune_eq _).2
    ⟨Finset.singleton_nonempty _, by cases r <;> decide⟩
  refine ⟨h, ?_⟩
  intro T hT hsub
  obtain ⟨x, hx⟩ := hT.1
  have heq : x = r := Finset.mem_singleton.mp (hsub hx)
  exact Finset.singleton_subset_iff.mpr (heq ▸ hx)

example : independent.IsRAF ({false} ∪ {true}) :=
  independent.isRAF_union (independent_singleton false).1 (independent_singleton true).1

example : independent.maxRAF = Finset.univ := by decide

-- Initially both reactants are present. Only the second reaction can make the first one's
-- catalyst, and the second reaction has no catalyst of its own. Two rounds are necessary.
private def cascade : CatalyticReactionSystem Bool Bool where
  food := {false}
  reactants _ := {false}
  products r := if r then {true} else ∅
  catalysts r := if r then ∅ else {true}

example : cascade.prune Finset.univ = {false} := by decide
example : cascade.prune {false} = ∅ := by decide
example : ¬ ∃ S, cascade.IsRAF S := cascade.maxRAF_eq_empty_iff.mp (by decide)

-- With no reaction labels, the full starting set is already empty at round zero.
private def noReactions : CatalyticReactionSystem Bool (Fin 0) where
  food := {true}
  reactants := Fin.elim0
  products := Fin.elim0
  catalysts := Fin.elim0

example : noReactions.maxRAF = ∅ := by decide

end CatalyticReactionSystemTest
