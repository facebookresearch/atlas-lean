/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.Digraph.Distance
import MathlibExt.Combinatorics.Digraph.Condensation
import MathlibExt.Combinatorics.Digraph.PathsBetween

/-! # Directed distance and condensation on small graphs -/

namespace Digraph

open Relation

-- In a single directed edge, reversing the endpoints changes distance one to infinity.
private theorem one_step : (pathGraph 1).ReachesIn 1 0 1 := reachesIn_one.mpr rfl

example : (pathGraph 1).edist 0 1 = 1 := by
  apply (edist_eq_natCast_iff (n := 1)).mpr
  refine ⟨one_step, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst k
  simp

private theorem no_return : ¬ ReflTransGen (pathGraph 1).Adj 1 0 := by
  intro h
  exact pathGraph_isAcyclic 1 0 (TransGen.trans_left (.single (reachesIn_one.mp one_step)) h)

example : (pathGraph 1).edist 1 0 = ⊤ := edist_eq_top.mpr no_return

example : (pathGraph 1).ediam Set.univ = ⊤ := by
  apply top_unique
  have h := (ediam_le_iff (G := pathGraph 1) (s := Set.univ)).mp le_rfl 1 trivial 0 trivial
  rwa [edist_eq_top.mpr no_return] at h

-- In the ambient 3-cycle the walk 0 → 1 → 2 can leave the set {0, 2}.
-- In its induced graph, 0 has no outgoing edge at all.
private def ends : Set (Fin 3) := {0, 2}

private def inducedEnds : Digraph ends where
  Adj x y := cycle3.Adj x.val y.val

example : cycle3.ediam ends = 2 ∧ inducedEnds.ediam Set.univ = ⊤ := by
  have e01 : cycle3.Adj 0 1 := rfl
  have e12 : cycle3.Adj 1 2 := rfl
  have e20 : cycle3.Adj 2 0 := rfl
  have d02 : cycle3.edist 0 2 = 2 := by
    apply (edist_eq_natCast_iff (n := 2)).mpr
    refine ⟨reachesIn_succ.mpr ⟨1, e01, reachesIn_one.mpr e12⟩, fun k hk => ?_⟩
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp
    · rw [reachesIn_one]
      exact (by decide : (2 : Fin 3) ≠ 0 + 1)
  constructor
  · apply le_antisymm
    · apply ediam_le_iff.mpr
      intro a ha b hb
      simp only [ends, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · simp
      · exact d02.le
      · exact (reachesIn_one.mpr e20).edist_le.trans (by decide)
      · simp
    · have h := (ediam_le_iff (G := cycle3) (s := ends)).mp le_rfl
        0 (by simp [ends]) 2 (by simp [ends])
      rwa [d02] at h
  · let x : ends := ⟨0, by simp [ends]⟩
    let y : ends := ⟨2, by simp [ends]⟩
    have hxy : ¬ ReflTransGen inducedEnds.Adj x y := by
      intro h
      rcases h.cases_head with he | ⟨v, hv, -⟩
      · have eq := congrArg Subtype.val he
        simp [x, y] at eq
      · have hv1 : v.val = 1 := hv
        have hmem := v.property
        simp [ends, hv1] at hmem
    apply top_unique
    have h := (ediam_le_iff (G := inducedEnds) (s := Set.univ)).mp le_rfl x trivial y trivial
    rwa [edist_eq_top.mpr hxy] at h

-- Surjectivity and edge preservation alone do not lift even a one-edge walk.
example : Function.Surjective (id : Fin 2 → Fin 2) ∧
    (∀ a b, (⊥ : Digraph (Fin 2)).Adj a b → (pathGraph 1).Adj (id a) (id b)) ∧
    (pathGraph 1).ReachesIn 1 0 1 ∧ ¬ (⊥ : Digraph (Fin 2)).ReachesIn 1 0 1 := by
  exact ⟨Function.surjective_id, fun _ _ h => False.elim h, one_step,
    fun h => reachesIn_one.mp h⟩

-- Each of two disjoint copies of the edge lifts the edge from its own starting vertex.
private def twoSheets : Digraph (Bool × Fin 2) where
  Adj x y := x.1 = y.1 ∧ (pathGraph 1).Adj x.2 y.2

example : ∃ z : Bool × Fin 2, z.2 = 1 ∧ twoSheets.ReachesIn 1 (true, 0) z :=
  ReachesIn.lift (G := twoSheets) (H := pathGraph 1) (f := Prod.snd) (x := (true, 0))
    (fun x y e => ⟨(x.1, y), ⟨rfl, e⟩, rfl⟩) one_step

-- The entire directed 3-cycle collapses to a single class, not to a self-loop.
example : cycle3.strongComponentOf 0 = cycle3.strongComponentOf 1 := by
  apply cycle3.strongComponentOf_eq_iff.mpr
  have h12 : cycle3.Adj 1 2 := rfl
  have h20 : cycle3.Adj 2 0 := rfl
  exact ⟨.single rfl, (ReflTransGen.single h12).tail h20⟩

example : ¬ cycle3.condensation.Adj (cycle3.strongComponentOf 0) (cycle3.strongComponentOf 0) :=
  cycle3.condensation_isAcyclic.irrefl _

-- An edge across two different components survives, but the edge in the other direction does not.
example : (pathGraph 1).condensation.Adj ((pathGraph 1).strongComponentOf 0)
    ((pathGraph 1).strongComponentOf 1) :=
  ⟨fun h => no_return ((pathGraph 1).strongComponentOf_eq_iff.mp h).2, 0, 1, rfl, rfl, rfl⟩

example : ¬ (pathGraph 1).condensation.Adj ((pathGraph 1).strongComponentOf 1)
    ((pathGraph 1).strongComponentOf 0) :=
  fun h => no_return ((pathGraph 1).condensation_reachable_iff.mp (.single h))

-- An edge may leave a component even though not every representative has that edge.
private def cycleWithExit : Digraph (Fin 3) where
  Adj i j := (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2)

example : cycleWithExit.condensation.Adj (cycleWithExit.strongComponentOf 0)
    (cycleWithExit.strongComponentOf 2) ∧ ¬ cycleWithExit.Adj 0 2 := by
  have e01 : cycleWithExit.Adj 0 1 := Or.inl ⟨rfl, rfl⟩
  have e10 : cycleWithExit.Adj 1 0 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  have c10 := cycleWithExit.strongComponentOf_eq_iff.mpr ⟨.single e10, .single e01⟩
  have dead (v : Fin 3) : ¬ cycleWithExit.Adj 2 v := by simp [cycleWithExit]
  have h20 : ¬ ReflTransGen cycleWithExit.Adj 2 0 := by
    intro h
    rcases h.cases_head with he | ⟨v, ev, -⟩
    · simp at he
    · exact dead v ev
  exact ⟨⟨fun h => h20 (cycleWithExit.strongComponentOf_eq_iff.mp h).2,
    1, 2, c10, rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, by simp [cycleWithExit]⟩

#print axioms Digraph.reachesIn_add
#print axioms Digraph.IsWalkBetween.exists_lift
#print axioms Digraph.edist_triangle
#print axioms Digraph.exists_isPathBetween_edist
#print axioms Digraph.edist_lt_card
#print axioms Digraph.condensation_reachable_iff
#print axioms Digraph.condensation_isAcyclic
#print axioms Digraph.condensation_chain_length_le

end Digraph
