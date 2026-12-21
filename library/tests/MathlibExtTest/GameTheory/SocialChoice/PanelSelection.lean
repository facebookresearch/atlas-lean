/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.SocialChoice.PanelSelection
import Mathlib.Data.Fin.VecNotation
import Mathlib.Probability.ProbabilityMassFunction.Monad
import Mathlib.Tactic.NormNum

open MathlibExt.GameTheory.SocialChoice.PanelSelection PanelInstance

/-! The example instance of Supplementary Information, Section 1: pool members Alice, Bob, Ciara,
Dan and Ella (`0`–`4`), features female, male, young and old (`0`–`3`), and `k = 3`. -/

private def features : Fin 4 → Finset (Fin 5) := ![{0, 2, 4}, {1, 3}, {0, 2, 3}, {1, 4}]

private def example1 : PanelInstance (Fin 5) (Fin 4) where
  k := 3
  featureSet := features
  lower := ![1, 1, 2, 1]
  upper := ![2, 2, 2, 1]
  exists_panel := ⟨{0, 1, 2}, by decide⟩

-- `{Alice, Bob, Ciara}` is a panel.
example : example1.IsPanel {0, 1, 2} := by decide

-- `{Alice, Ciara, Dan}` has three young members, above the upper quota `2`.
example : ¬ example1.IsPanel {0, 2, 3} := by decide

-- A set of two people is not a panel.
example : ¬ example1.IsPanel {0, 1} := by decide

-- The instance has exactly the five panels listed in the source.
example : Fintype.card example1.Panel = 5 := by decide

/-! The selection algorithm that outputs, on every instance, a panel chosen once and for all. -/

private noncomputable def fixedPanel : SelectionAlgorithm (Fin 5) (Fin 4) :=
  fun I => PMF.pure ⟨I.exists_panel.choose, I.exists_panel.choose_spec⟩

-- Under a point mass on a panel, the selection probability is `1` on the panel and `0` off it.
example (P : example1.Panel) (i : Fin 5) :
    selectionProbability (PMF.pure P) i = if i ∈ (P : Finset (Fin 5)) then 1 else 0 := by
  rw [selectionProbability, PMF.toOuterMeasure_pure_apply]
  split_ifs <;> simp_all

-- The selection probabilities of an algorithm form a probability allocation of each instance.
example (I : PanelInstance (Fin 5) (Fin 4)) :
    IsProbabilityAllocation I (fixedPanel.allocation I).1 :=
  (fixedPanel.allocation I).2

-- Every selection algorithm is optimal for a constant fairness measure.
example (A : SelectionAlgorithm (Fin 5) (Fin 4)) : IsOptimal (fun _ _ => ⊥) A :=
  fun _ _ => le_rfl

/-! The leximin order on two pool members: `(1/2, 1/2)` is fairer than `(0, 1)`. -/

private theorem sortedAllocation_eq (a b : ℝ) (h : a ≤ b) :
    sortedAllocation ![a, b] = [a, b] := by
  rw [sortedAllocation, Fin.univ_val_map, Multiset.coe_sort]
  exact List.mergeSort_eq_self _ (by simpa using h)

example : LeximinLE ![(0 : ℝ), 1] ![1 / 2, 1 / 2] := by
  rw [LeximinLE, sortedAllocation_eq _ _ (by norm_num), sortedAllocation_eq _ _ (by norm_num)]
  exact Or.inr (List.Lex.rel (by norm_num))

example : ¬ LeximinLE ![(1 : ℝ) / 2, 1 / 2] ![0, 1] := by
  rw [LeximinLE, sortedAllocation_eq _ _ (by norm_num), sortedAllocation_eq _ _ (by norm_num)]
  rintro (h | h)
  · norm_num at h
  · rw [List.cons_lex_cons_iff] at h
    norm_num at h
