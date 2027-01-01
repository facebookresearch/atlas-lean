/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import
  CSLibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThreePathwidthPlanarMaxDegreeThreeMemNP

/-!
# Tests for planar subcubic pathwidth

At width one the two edges of a three-vertex path fit in consecutive bags. A star
with four leaves violates the degree bound even when the width budget is generous.
-/

namespace CSLibExtTest.Complexity.NPComplete
namespace PathwidthPlanarMaxDegreeThreePathwidthPlanarMaxDegreeThreeMemNP

open MetaMathlibExt.Complexity.NPComplete.PathwidthPlanarMaxDegreeThree
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (Graph PathwidthChordalGraphsInstance PathwidthChordalGraphsFeasible)
open MetaMathlibExt.BitstringEncoding

private abbrev path : PathwidthChordalGraphsInstance := (3, [(0, 1), (0, 2)], 1)

private lemma spokes {u v : Fin 3} (h : (Graph path).Adj u v) :
    (u = 0 ∧ v = 1) ∨ (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 0) := by
  change u ≠ v ∧ ((u.val, v.val) ∈ [(0, 1), (0, 2)] ∨
    (v.val, u.val) ∈ [(0, 1), (0, 2)]) at h
  revert u v
  decide

private lemma drawing : (Graph path).IsPlanar := by
  let f (v : Fin 3) : ℝ × ℝ :=
    (if v = 1 then 1 else 0, if v = 2 then 1 else 0)
  have inj : Function.Injective f := by
    intro u v h
    simp only [f, Prod.mk.injEq] at h
    split_ifs at h <;> simp_all
    omega
  refine .inr ⟨f, inj, fun _ _ e => inj.ne e.ne, ?_⟩
  intro u v a b e g ne p hp
  obtain ⟨⟨t, -, -, x, y⟩, ⟨s, -, -, z, w⟩⟩ := hp
  rcases spokes e with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases spokes g with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals try exact (ne rfl).elim
  all_goals try exact (ne (Set.pair_comm ..)).elim
  all_goals
    have h : p = f 0 := by
      apply Prod.ext <;> simp [f] at x y z w ⊢ <;> assumption
    simp [h]

private lemma pathYes : pathwidthPlanarMaxDegreeThreeDec (bitEncode path) = true := by
  classical
  simp only [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq]
  refine ⟨⟨by decide, drawing, ?_, by decide⟩, ?_⟩
  · intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact (Finset.card_le_univ _).trans (by decide)
  let X (t : Fin 2) : Finset (Fin 3) := if t = 0 then {0, 1} else {0, 2}
  refine ⟨2, X, ⟨?_, ?_, ?_⟩, ?_⟩
  · change ∀ v : Fin 3, ∃ t, v ∈ X t
    unfold X
    decide
  · intro u v h
    rcases spokes h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      unfold X <;> decide
  · intro v a b c ab bc ha hc
    rcases (show b = a ∨ b = c by omega) with rfl | rfl <;> assumption
  · unfold X
    decide

private abbrev star : PathwidthChordalGraphsInstance :=
  (5, [(0, 1), (0, 2), (0, 3), (0, 4)], 3)

private lemma starNo : pathwidthPlanarMaxDegreeThreeDec (bitEncode star) ≠ true := by
  classical
  intro yes
  simp only [pathwidthPlanarMaxDegreeThreeDec, bitDecode_bitEncode, decide_eq_true_eq] at yes
  obtain ⟨h, -⟩ := yes
  have deg := h.2.2.1 0
  rw [← SimpleGraph.card_neighborFinset_eq_degree] at deg
  apply deg.not_gt
  refine Finset.three_lt_card.mpr ⟨1, ?_, 2, ?_, 3, ?_, 4, ?_, by decide⟩
  all_goals
    rw [SimpleGraph.mem_neighborFinset]
    simp [Graph, star, Cslib.Complexity.Karp.edgeGraph]

example : ∃ (p : Polynomial ℕ) (V : List Bool × List Bool → Bool),
    Cslib.Complexity.IsPolyTime V ∧
    (∃ w : List Bool, w.length ≤ p.eval (bitEncode path).length ∧ V (bitEncode path, w) = true) ∧
    ¬ ∃ w : List Bool, w.length ≤ p.eval (bitEncode star).length ∧
      V (bitEncode star, w) = true := by
  obtain ⟨p, V, poly, spec⟩ := pathwidthPlanarMaxDegreeThree_mem_NP
  exact ⟨p, V, poly, (spec _).mp pathYes, fun h => starNo ((spec _).mpr h)⟩

example : pathwidthPlanarMaxDegreeThreeDec (bitEncode ((3, [(0, 1), (1, 2)], 0) :
    PathwidthChordalGraphsInstance)) = false := by
  simp [pathwidthPlanarMaxDegreeThreeDec, WellFormed]

example : pathwidthPlanarMaxDegreeThreeDec [true] = false := by
  have bad : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := by decide
  simp [pathwidthPlanarMaxDegreeThreeDec, bad]

end PathwidthPlanarMaxDegreeThreePathwidthPlanarMaxDegreeThreeMemNP
end CSLibExtTest.Complexity.NPComplete
