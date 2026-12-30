/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.TreeBH
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests of TreeBH and selective error

The root has children 1 and 2. Only 1 has a child, node 3, the only true null.
-/

open MathlibExt.Probability.Statistics.MultipleTesting MeasureTheory

namespace MathlibExtTest.Probability.Statistics.MultipleTesting.TreeBH

private def tree : HypothesisTree 4 where
  graph := ⟨fun i j => (i = 0 ∧ (j = 1 ∨ j = 2)) ∨ (i = 1 ∧ j = 3)⟩
  root := 0
  rooted := by
    rw [Digraph.isRootedTree_iff]
    refine ⟨by decide, ?_, ?_⟩
    · intro i hi
      fin_cases i
      · exact (hi rfl).elim
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
    intro i
    fin_cases i
    · exact .refl
    · exact .single (by decide)
    · exact .single (by decide)
    · exact .tail (b := (1 : Fin 4)) (.single (by decide)) (by decide)
  level := ![0, 1, 1, 2]
  level_root := rfl
  level_child := by decide
  nulls := {3}
  null_child := by decide

private theorem family_zero : tree.family 0 = {1, 2} := by
  ext i
  simp [tree]

private theorem family_one : tree.family 1 = {3} := by
  ext i
  simp [tree]

private theorem family_two : tree.family 2 = ∅ := by
  ext i
  simp [tree]

-- A branch stopping at node 2 contributes zero, not a renormalization of the lone discovery.
example : tree.selectiveError Finset.univ 2 tree.root = 1 / 2 := by
  change tree.selectiveError Finset.univ 2 0 = _
  norm_num [HypothesisTree.selectiveError_succ, HypothesisTree.selectiveError_zero,
    family_zero, family_one, family_two, show tree.nulls = {3} from rfl]

-- The same calculation as an expectation under a point mass on the rejection set.
example (R : {R // tree.IsHierarchical R}) :
    tree.selectiveFDR ⟨Measure.dirac R, inferInstance⟩ 2 =
      ∑ i ∈ tree.selected R.val 1,
        tree.familyWeight R.val i * falseDiscoveryProportion tree.nulls (R.val ∩ tree.family i) := by
  refine (tree.selectiveFDR_eq_integral ⟨Measure.dirac R, inferInstance⟩ 2).trans ?_
  change (∫ S, tree.selectiveError S.val 2 tree.root ∂Measure.dirac R) = _
  rw [integral_dirac]
  exact tree.selectiveError_eq_sum R.val R.property 1

-- Only one of the two children was rejected: its family has full weight but half target.
example (q : ℝ) : tree.familyWeight {0, 1} 1 = 1 ∧ tree.workingLevel {0, 1} q 1 = 1 / 2 * q := by
  have h : tree.graph.Adj tree.root 1 := Or.inl ⟨rfl, Or.inl rfl⟩
  have ha : tree.ancestors 1 = {0} := by rw [tree.ancestors_child h, tree.ancestors_root]; rfl
  have hs : ({0, 1} : Finset (Fin 4)) ∩ {1, 2} = {1} := by decide
  norm_num [HypothesisTree.familyWeight_eq, HypothesisTree.workingLevel_eq, ha, family_zero, hs]

-- A tested root can prevent even zero p-values from being selected below it.
example (p : Fin 4 → ℝ) (q : ℕ → ℝ) (h : q 0 < p tree.root) (L : ℕ) :
    tree.treeBH p q true L = ∅ := by
  induction L with
  | zero => simp [HypothesisTree.treeBH_zero, not_le.mpr h]
  | succ n ih => simp [HypothesisTree.treeBH_succ, ih, HypothesisTree.selected_eq_filter]

-- At zero target, automatic rejection of the root exposes exactly its zero-valued children.
example (p : Fin 4 → ℝ) (h : p 1 = 0) (h' : 0 < p 2) :
    tree.treeBH p (fun _ => 0) false 1 = {0, 1} := by
  have hs : tree.selected {tree.root} 0 = {0} := by
    simp [HypothesisTree.selected_eq_filter]; rfl
  simp only [HypothesisTree.treeBH_succ, HypothesisTree.treeBH_zero, true_or, ite_true, hs,
    Finset.singleton_biUnion, HypothesisTree.workingLevel_eq, mul_zero, bhRejections, zero_mul,
    zero_div, Function.comp_apply]
  rw [← Finset.filter_image (p := fun i => p i ≤ 0), Finset.image_orderEmbOfFin_univ, family_zero]
  simp [Finset.filter_insert, Finset.filter_singleton, h, h'.not_ge, show tree.root = 0 from rfl,
    Finset.pair_comm]

-- The Simes combination of a single child is its p-value.
example (p : Fin 4 → ℝ) (h : (tree.family 1).Nonempty) : tree.simesPValue p 1 h = p 3 := by
  have he (j : Fin (tree.family 1).card) : (tree.family 1).orderEmbOfFin rfl j = 3 := by
    have hj := (tree.family 1).orderEmbOfFin_mem rfl j
    simpa only [family_one, Finset.mem_singleton] using hj
  have hc : (tree.family 1).card = 1 := by simp [family_one]
  have hz (j : Fin (tree.family 1).card) : j.val = 0 := by omega
  simp [HypothesisTree.simesPValue_eq, he, hz, hc]
  exact Finset.inf'_const _ _

end MathlibExtTest.Probability.Statistics.MultipleTesting.TreeBH
