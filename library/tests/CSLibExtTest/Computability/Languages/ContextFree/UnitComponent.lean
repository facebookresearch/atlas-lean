/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.UnitComponent

/-!
# Tests for contraction of the unit graph

Two vertices point to one another. Only one points to a third vertex, whose sole production
erases it. This tests both sides of the boundary between contraction and unit elimination.
-/

namespace Cslib.Language.UnitComponentTests

private inductive Vertex | near | far | stop
  deriving DecidableEq

open Vertex

private abbrev edge (x y : Vertex) : ContextFreeRule Bool Vertex := ⟨x, [.nonterminal y]⟩

private abbrev sample : ContextFreeGrammar Bool where
  NT := Vertex
  initial := near
  rules := {edge near far, edge far near, edge far stop, ⟨stop, []⟩}

private abbrev image := unitComponent sample

private theorem merged : image near = image far :=
  unitComponent_eq_iff.mpr ⟨.single (by decide), .single (by decide)⟩

private theorem separated : image far ≠ image stop := by
  intro h
  have back := (unitComponent_eq_iff.mp h).2
  have sink (v : Vertex) : edge stop v ∉ sample.rules := by cases v <;> decide
  have : far = stop := (Relation.reflTransGen_iff_eq sink).mp back
  cases this

-- A rule leaving the far representative is still available at the near representative's class.
example : (⟨image near, [.nonterminal (image stop)]⟩ : ContextFreeRule Bool _) ∈
    (unitComponentGrammar sample).rules := by
  rw [merged]
  exact mem_unitComponentGrammar_unit_iff.mpr ⟨separated, far, stop, rfl, rfl, by decide⟩

-- The opposite pair no longer gives even a self-loop.
example : (⟨image near, [.nonterminal (image far)]⟩ : ContextFreeRule Bool _) ∉
    (unitComponentGrammar sample).rules :=
  fun h => (mem_unitComponentGrammar_unit_iff.mp h).1 merged

-- The empty word is reached through a unit path and an erasing production.
example : ([] : List Bool) ∈ (unitComponentGrammar sample).language := by
  rw [unitComponentGrammar_language]
  apply mem_language_iff_yields.mpr
  exact yields_of_rule (g := sample) (r := edge near far) (by decide)
    (yields_of_rule (g := sample) (r := edge far stop) (by decide)
      (yields_of_rule (g := sample) (r := ⟨stop, []⟩) (by decide) Yields.nil))

end Cslib.Language.UnitComponentTests
