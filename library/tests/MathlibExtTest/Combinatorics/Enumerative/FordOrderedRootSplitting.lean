/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.FordOrderedRootSplitting
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Tests of the ordered Ford splitting rule

At a root with two children of equal size, symmetry depends on their shapes, not just
their leaf counts. The fixtures contrast a balanced
four-leaf shape with a comb and also check duplicate removal for isomorphic children.
-/

namespace MathlibExtTest.Combinatorics.Enumerative.FordOrderedRootSplitting

open WantedExt.Biology.FordsAlphaModelWanted

private abbrev S := BinaryTree Unit
private abbrev leaf : S := .nil
private abbrev join (l r : S) := BinaryTree.node () l r
private abbrev cherry := join leaf leaf
private abbrev three := join leaf cherry
private abbrev balanced := join cherry cherry
private abbrev comb := join leaf three

private lemma split (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) (l r : S) :
    orderedShapeProbability α (l.numLeaves + r.numLeaves) (join l r) =
      splitWeight α l.numLeaves r.numLeaves * orderedShapeProbability α l.numLeaves l *
        orderedShapeProbability α r.numLeaves r := by
  have hl : 0 < l.numLeaves := by rw [l.numLeaves_eq_numNodes_succ]; omega
  have hr : 0 < r.numLeaves := by rw [r.numLeaves_eq_numNodes_succ]; omega
  simpa only [Nat.add_sub_cancel_left] using orderedShapeProbability_join α h0 h1
    (l.numLeaves + r.numLeaves) l.numLeaves hl (by omega) l r rfl (by omega)

private lemma one (α : ℝ) : orderedShapeProbability α 1 leaf = 1 := by
  simp [orderedShapeProbability, shapeProbability, growthHistories, orderings]
private lemma two (α : ℝ) : orderedShapeProbability α 2 cherry = 1 := by
  simp [orderedShapeProbability, shapeProbability, growthHistories, orderings]

-- Under uniform choice of pendant arcs (α = 0), the balanced drawing has twice the mass of
-- one particular four-leaf comb drawing. At α = 1/2 these two ordered probabilities coincide.
private lemma four (α : ℝ) (h0 : 0 ≤ α) (h1 : α < 1) :
    orderedShapeProbability α 4 balanced = (1 - α) / (3 - α) ∧
      orderedShapeProbability α 4 comb = 1 / (2 * (3 - α)) := by
  have h3 := split α h0 h1 leaf cherry
  have hb := split α h0 h1 cherry cherry
  have hc := split α h0 h1 leaf three
  norm_num only [BinaryTree.numLeaves, Nat.reduceAdd, one, two, one_mul, mul_one] at h3 hb hc
  rw [h3] at hc
  norm_num [splitWeight, gamma, phi, Nat.choose] at hb hc
  constructor
  · rw [hb]; field_simp [show 1 - α ≠ 0 by linarith, show 2 - α ≠ 0 by linarith,
      show 3 - α ≠ 0 by linarith]; ring
  · rw [hc]; field_simp [show 1 - α ≠ 0 by linarith, show 2 - α ≠ 0 by linarith,
      show 3 - α ≠ 0 by linarith]; ring

example : orderedShapeProbability 0 4 balanced = 1 / 3 ∧
    orderedShapeProbability 0 4 comb = 1 / 6 := by norm_num [four 0 le_rfl zero_lt_one]

-- Independently evaluate the original history lists, without the splitting theorem. At
-- α = 1/3 the unordered comb has mass 3/4, shared among four distinct drawings.
example : shapeProbability (1 / 3) 4 comb = 3 / 4 ∧
    orderedShapeProbability (1 / 3) 4 comb = 3 / 16 := by
  have orbit : (orderings comb).card = 4 := by decide
  have raw : shapeProbability (1 / 3) 4 comb = 3 / 4 := by
    norm_num [shapeProbability, growthHistories, insertionWeights, List.map_append,
      List.flatMap_cons, List.map_cons, List.sum_cons, orderings, comb, three, cherry, leaf, join]
  refine ⟨raw, ?_⟩; rw [orderedShapeProbability, raw, orbit]; norm_num

-- Two nonisomorphic four-leaf children have two possible root orders, whereas two copies
-- of the same shape have no extra doubling at the root.
example : (orderings (join balanced comb)).card = 8 ∧
    (orderings (join comb comb)).card = 16 := by decide

example : orderedShapeProbability (1 / 2) 8 (join balanced comb) = 1 / 429 := by
  have e := split (1 / 2) (by norm_num) (by norm_num) balanced comb
  have h := four (1 / 2) (by norm_num) (by norm_num)
  norm_num [BinaryTree.numLeaves, h.1, h.2, splitWeight, gamma, phi, Nat.choose] at e
  exact e

end MathlibExtTest.Combinatorics.Enumerative.FordOrderedRootSplitting
