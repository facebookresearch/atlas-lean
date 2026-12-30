/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.TokenGraph
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Boundary configurations, blocked slides and a base with two nontrivial components. -/

namespace SimpleGraph.TokenTests

private def start : Set.powersetCard (Fin 3) 2 :=
  ⟨{0, 1}, by rw [Set.powersetCard.mem_iff]; decide⟩
private def middle : Set.powersetCard (Fin 3) 2 :=
  ⟨{0, 2}, by rw [Set.powersetCard.mem_iff]; decide⟩
private def finish : Set.powersetCard (Fin 3) 2 :=
  ⟨{1, 2}, by rw [Set.powersetCard.mem_iff]; decide⟩

-- The middle path vertex is occupied, so the endpoint exchange takes two slides.
example : ¬ ((pathGraph 3).tokenGraph 2).Adj start finish ∧
    ((pathGraph 3).tokenGraph 2).Reachable start finish := by
  constructor
  · rw [tokenGraph_adj_iff]; decide
  · have first : ((pathGraph 3).tokenGraph 2).Adj start middle := by rw [tokenGraph_adj_iff]; decide
    have last : ((pathGraph 3).tokenGraph 2).Adj middle finish := by rw [tokenGraph_adj_iff]; decide
    exact first.reachable.trans last.reachable

private def pairs : SimpleGraph (Fin 4) where
  Adj x y := x ≠ y ∧ x.val / 2 = y.val / 2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def splitA : Set.powersetCard (Fin 4) 2 :=
  ⟨{0, 2}, by rw [Set.powersetCard.mem_iff]; decide⟩
private def splitB : Set.powersetCard (Fin 4) 2 :=
  ⟨{1, 3}, by rw [Set.powersetCard.mem_iff]; decide⟩
private def leftOnly : Set.powersetCard (Fin 4) 2 :=
  ⟨{0, 1}, by rw [Set.powersetCard.mem_iff]; decide⟩

private theorem distinctCC : pairs.connectedComponentMk 0 ≠ pairs.connectedComponentMk 2 := by
  intro eq
  obtain ⟨p⟩ := ConnectedComponent.exact eq
  have classEq {x y} (w : pairs.Walk x y) : x.val / 2 = y.val / 2 := by
    induction w with
    | nil => rfl
    | cons h _ ih => exact h.2.trans ih
  exact (by decide : (0 : ℕ) / 2 ≠ 2 / 2) (classEq p)

-- Tokens on different edges can move separately, but no move can shift a token between components.
example : (pairs.tokenGraph 2).Reachable splitA splitB ∧
    ¬ (pairs.tokenGraph 2).Reachable splitA leftOnly := by
  classical
  have ab : pairs.connectedComponentMk 0 = pairs.connectedComponentMk 1 :=
    ConnectedComponent.sound (show pairs.Adj 0 1 from ⟨by decide, rfl⟩).reachable
  have cd : pairs.connectedComponentMk 2 = pairs.connectedComponentMk 3 :=
    ConnectedComponent.sound (show pairs.Adj 2 3 from ⟨by decide, rfl⟩).reachable
  constructor
  · apply (tokenGraph_reachable_iff ..).mpr
    intro C
    simp only [componentTokenCount, splitA, splitB, Finset.filter_insert,
      Finset.filter_singleton, ab, cd]
    split_ifs <;> decide
  · intro h
    have bad := (tokenGraph_reachable_iff ..).mp h (pairs.connectedComponentMk 0)
    simp only [splitA, leftOnly, componentTokenCount, Finset.filter_insert, Finset.filter_singleton,
      ← ab, distinctCC.symm, ite_false, ite_true] at bad
    exact (by decide : ¬ (1 = 2)) bad

example : (pairs.tokenGraph 0).Connected ∧ (pairs.tokenGraph 4).Connected := by
  constructor <;> rw [tokenGraph_connected_iff] <;> simp

example : ¬ (pairs.tokenGraph 5).Connected := by rw [tokenGraph_connected_iff]; simp

example : ((pathGraph 3).tokenGraph 2).Connected :=
  (connected_pathGraph_add_one 2).tokenGraph (by decide)

-- Even an empty base has one zero-token configuration, although the base is not connected.
example : ((⊥ : SimpleGraph (Fin 0)).tokenGraph 0).Connected := by
  rw [tokenGraph_connected_iff]; simp

end SimpleGraph.TokenTests
