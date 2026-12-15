/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SerreGraph

/-!
# Tests for Serre graphs

The segment with one geometric edge `{e, ē}` between two vertices is a Serre graph, and swapping
`e` with `ē` reverses orientation; `{e}` is an orientation, `e` followed by `ē` is a path that
backtracks, the segment is a tree, the one-vertex loop graph and the empty graph are not, and the
swap of `e` and `ē` is an inversion.
-/

public section

open MathlibExt.GroupTheory

namespace MathlibExtTest.GroupTheory.SerreGraph

/-- The segment: two vertices `false`, `true`, and the oriented edges `false → true` (`false`) and
its reverse (`true`). -/
def segment : SerreGraph Bool Bool where
  o e := e
  t e := !e
  bar e := !e
  bar_ne e := by cases e <;> decide
  bar_bar e := by cases e <;> rfl
  o_bar _ := rfl

/-- `{false}` is an orientation of the segment. -/
example : segment.IsOrientation {false} := by
  intro e
  cases e <;> simp [segment]

/-- An edge followed by its reverse is a path that is not reduced. -/
example : segment.IsPath [false, true] ∧ ¬ segment.IsReduced [false, true] := by
  simp [SerreGraph.IsPath, SerreGraph.IsReduced, segment]

/-- In the segment the terminus of the reverse edge is the origin of the edge. -/
example : segment.t (segment.bar false) = segment.o false :=
  segment.t_bar false

/-- The segment is a tree: the only edge that can follow `e` is `ē`, so nonempty reduced paths
have length one, and a single edge is not closed. -/
example : segment.IsTree := by
  refine ⟨⟨false⟩, ?_, ?_⟩
  · intro v w
    cases v <;> cases w
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single ⟨false, rfl, rfl⟩
    · exact Relation.ReflTransGen.single ⟨true, rfl, rfl⟩
    · exact Relation.ReflTransGen.refl
  · intro e p hpath hred
    cases p with
    | nil => cases e <;> decide
    | cons e₂ p =>
      have h₁ : segment.t e = segment.o e₂ := (List.isChain_cons_cons.mp hpath).1
      have h₂ : e₂ ≠ segment.bar e := (List.isChain_cons_cons.mp hred).1
      exact absurd h₁.symm h₂

/-- One vertex with a loop pair `{e, ē}`. -/
def loopGraph : SerreGraph Unit Bool where
  o _ := ()
  t _ := ()
  bar e := !e
  bar_ne e := by cases e <;> decide
  bar_bar e := by cases e <;> rfl
  o_bar _ := rfl

/-- The loop is a nonempty reduced closed path, so the loop graph is not a tree. -/
example : ¬ loopGraph.IsTree := fun ⟨_, _, h⟩ =>
  h false [] (List.isChain_singleton _) (List.isChain_singleton _) rfl

/-- The swap of `false` and `true` sends the edge `false` to its reverse, so the permutation group
of `Bool` does not act on the segment without inversions. -/
example : ¬ segment.IsWithoutInversions (Equiv.Perm Bool) := fun h =>
  h.2 (Equiv.swap false true) false (by simp [segment])

/-- The graph with no vertices and no edges. -/
def emptyGraph : SerreGraph Empty Empty where
  o e := e.elim
  t e := e.elim
  bar e := e.elim
  bar_ne e := e.elim
  bar_bar e := e.elim
  o_bar e := e.elim

/-- A tree is nonempty, so the empty graph is not a tree. -/
example : ¬ emptyGraph.IsTree := fun ⟨⟨v⟩, _⟩ => v.elim

end MathlibExtTest.GroupTheory.SerreGraph
