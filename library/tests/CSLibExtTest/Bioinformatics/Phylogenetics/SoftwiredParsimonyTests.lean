/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Phylogenetics.SoftwiredParsimony
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Fin

/-!
# Tests for softwired parsimony

A taxon can attach to either of two internal vertices. At the first site it should attach
to the root, at the second to the other vertex. Keeping one tree for both sites costs more.
-/

namespace CSLibExtTest.Bioinformatics.Phylogenetics.SoftwiredParsimony

open Cslib.Bioinformatics.Phylogenetics.Parsimony Finset Relation

-- A unary root survives, a unary nonroot is bypassed, and a childless nonroot survives.
example : retained (0 : Fin 3) (fun i => if i = 2 then 1 else 0) = {2} := by decide

example : arcs ({2} : Finset (Fin 3))
    (jump 0 (fun i => if i = 2 then 1 else 0) Fin.val {2}) = {(0, 2)} := by
  have he : jump (0 : Fin 3) (fun i => if i = 2 then 1 else 0) Fin.val {2} 2 = 0 := by
    change climb (0 : Fin 3) (fun i => if i = 2 then 1 else 0) Fin.val {2} 1 = 0
    rw [climb.eq_1, dite_eq_left (by decide)]
    change climb (0 : Fin 3) (fun i => if i = 2 then 1 else 0) Fin.val {2} 0 = 0
    rw [climb.eq_1, dite_eq_right (by decide)]
  simp [arcs, he]

-- An unlabelled leaf accepts either state independently of its marker.
example : Binary.Realizes (Binary.marker false none) true 0 := by rw [Binary.marker_iff]; simp
example : ¬Binary.Realizes (Binary.marker false (some false)) true 0 := by
  rw [Binary.marker_iff]
  simp

private abbrev V := Fin 7

private def predOf (b : Bool) (v : V) : V :=
  if v = 6 then (if b then 1 else 0) else if v = 4 ∨ v = 5 then 1 else 0

private def net : Digraph V :=
  ⟨fun u v => v ≠ 0 ∧ (predOf false v = u ∨ predOf true v = u)⟩

private instance decNet : DecidableRel net.Adj := fun u v =>
  inferInstanceAs (Decidable (v ≠ 0 ∧ (predOf false v = u ∨ predOf true v = u)))

private theorem acyclic : net.IsAcyclic := by
  have step : ∀ u v, net.Adj u v → u < v := by decide
  exact Digraph.IsTopologicalOrder.isAcyclic (σ := finCongr (Fintype.card_fin 7).symm)
    (fun {u v} h => step u v h)

private def chooseTree (b : Bool) : Switch net 0 := fun v =>
  ⟨predOf b v, Digraph.mem_parentsOf.mpr ⟨v.property, by cases b <;> simp⟩⟩

private theorem reachable : ∀ v, ReflTransGen net.Adj 0 v := by
  obtain ⟨h, ht⟩ := selected_tree net 0 acyclic (chooseTree false)
  exact fun v => ReflTransGen.mono (fun _ _ h' => h h') _ _ (ht.2.2.2 v)

private def tree (b : Bool) : Display V := (univ, arcs (univ.erase 0) (predOf b))

private theorem displayed_eq (b : Bool) : displayed 0 net acyclic (chooseTree b) = tree b := by
  have hp : parent net 0 (chooseTree b) = predOf b := by
    funext v
    by_cases hv : v = 0
    · subst v; rfl
    · simp [parent, hv, chooseTree]
  have hb : retained 0 (predOf b) = univ.erase 0 := by cases b <;> decide +kernel
  simp [displayed, hp, hb, jump_all, tree]

private theorem trees : displays 0 net acyclic = {tree false, tree true} := by
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · intro T ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl <;>
      exact mem_image.mpr ⟨chooseTree _, mem_univ _, displayed_eq _⟩
  · rw [card_pair (by decide +kernel : tree false ≠ tree true)]
    exact (card_displays_le 0 net acyclic reachable).trans (by decide +kernel)

private def leaf := Equiv.refl ↥net.leaves

-- With no columns even the empty alphabet needs no default state.
example : softwiredScore net 0 acyclic reachable leaf (fun _ _ : Empty => (0 : ℝ))
    (by simp) (by simp) (k := 0) (fun i => Fin.elim0 i) ∅ = 0 := by
  simp [softwiredScore]

private def paint (i : Fin 2) (x y : Bool) (v : V) : Bool :=
  if v = 0 then x else if v = 1 then y else
    if v = 6 then decide (i = 1) else decide (v = 4 ∨ v = 5)

private def obs (i : Fin 2) (v : ↥net.leaves) := paint i false true v.val

private def unit (x y : Bool) : ℕ := if x = y then 0 else 1

private def W (x y : Bool) : ℝ := unit x y

private def best (b : Bool) (i : Fin 2) : ℕ := if b = decide (i = 1) then 1 else 2

private theorem tree_cost (b : Bool) (i : Fin 2) :
    treeCost leaf W (obs i) (tree b) = (best b i : ℝ) := by
  have h : ∀ b i x y, best b i ≤ charge unit (tree b) (paint i x y) := by decide +kernel
  have e : ∀ b i, charge unit (tree b) (paint i false true) = best b i := by decide +kernel
  have cast (f : V → Bool) : charge W (tree b) f = ((charge unit (tree b) f : ℕ) : ℝ) := by
    simp [charge, W]
  apply IsLeast.csInf_eq
  constructor
  · exact ⟨paint i false true, fun x => rfl, by rw [cast, e]⟩
  · rintro _ ⟨f, hf, rfl⟩
    have he : f = paint i (f 0) (f 1) := by
      funext v
      fin_cases v
      · rfl
      · rfl
      all_goals exact hf ⟨_, by decide⟩
    rw [cast]
    exact Nat.cast_le.mpr (by rw [he]; exact h b i _ _)

private theorem nonneg (x y) : 0 ≤ W x y := Nat.cast_nonneg _
private theorem diag (x) : W x x = 0 := by simp [W, unit]

private noncomputable def score := softwiredScore net 0 acyclic reachable leaf W nonneg diag obs

private theorem score_eq (blocks : Finset (Finset (Fin 2))) :
    score blocks = ∑ B ∈ blocks, min (∑ i ∈ B, (best false i : ℝ))
      (∑ i ∈ B, (best true i : ℝ)) := by
  unfold score
  rw [softwiredScore_blocks]
  apply sum_congr rfl
  intro B _
  unfold blockCost
  rw [trees]
  have he : {c | ∃ T ∈ ({tree false, tree true} : Finset (Display V)),
      (∑ i ∈ B, treeCost leaf W (obs i) T) = c} =
      {∑ i ∈ B, (best false i : ℝ), ∑ i ∈ B, (best true i : ℝ)} := by
    ext c
    simp [tree_cost, eq_comm, or_and_right, exists_or]
  rw [he, csInf_pair]

example : score {{0}, {1}} = 2 ∧ score {univ} = 3 := by
  rw [score_eq, score_eq]
  norm_num [best, Fin.sum_univ_succ]

end CSLibExtTest.Bioinformatics.Phylogenetics.SoftwiredParsimony
