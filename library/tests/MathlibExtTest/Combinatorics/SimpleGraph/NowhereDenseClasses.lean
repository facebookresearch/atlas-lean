/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.NowhereDenseClasses
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for nowhere dense graph classes

The complete graph on two vertices has a depth-`0` minor model in itself, and contracting one edge
of the 4-cycle gives a depth-`1` minor model of the triangle. The class of edgeless graphs is
nowhere dense, and the class of complete graphs is not.
-/

open SimpleGraph

namespace MathlibExtTest.Combinatorics.SimpleGraph.NowhereDenseClasses

/-- The complete graph on two vertices has a depth-`0` minor model in itself. -/
example : Nonempty ((⊤ : SimpleGraph (Fin 2)).DepthMinorModel (⊤ : SimpleGraph (Fin 2)) 0) :=
  nonempty_depthMinorModel_zero_iff.mpr (IsContained.refl _)

/-- Contracting the edge `01` of the 4-cycle gives a depth-`1` minor model of the triangle. -/
example : Nonempty ((cycleGraph 4).DepthMinorModel (⊤ : SimpleGraph (Fin 3)) 1) := by
  refine ⟨{
    branch := ![{0, 1}, {2}, {3}],
    center := ![0, 2, 3],
    center_mem := fun w => by fin_cases w <;> simp,
    pairwise_disjoint := fun w w' hne => by
      fin_cases w <;> fin_cases w' <;> simp_all [Set.disjoint_left],
    exists_walk := fun w v hv => ?_,
    exists_adj := fun w w' hww' => ?_ }⟩
  · fin_cases w <;> simp at hv
    · rcases hv with rfl | rfl
      · exact ⟨Walk.nil, by simp⟩
      · have h01 : (cycleGraph 4).Adj 0 1 := by simp [cycleGraph_adj]
        exact ⟨Walk.cons h01 Walk.nil, by simp, by simp⟩
    · subst hv
      exact ⟨Walk.nil, by simp⟩
    · subst hv
      exact ⟨Walk.nil, by simp⟩
  · fin_cases w <;> fin_cases w' <;> simp at hww'
    · exact ⟨1, by simp, 2, by simp, by simp [cycleGraph_adj]⟩
    · exact ⟨0, by simp, 3, by simp, by simp [cycleGraph_adj]; decide⟩
    · exact ⟨2, by simp, 1, by simp, by simp [cycleGraph_adj]⟩
    · exact ⟨2, by simp, 3, by simp, by simp [cycleGraph_adj]⟩
    · exact ⟨3, by simp, 0, by simp, by simp [cycleGraph_adj]; decide⟩
    · exact ⟨3, by simp, 2, by simp, by simp [cycleGraph_adj]⟩

/-- The class of edgeless graphs is nowhere dense. -/
example : IsNowhereDenseClass.{0} fun V G => G = (⊥ : SimpleGraph V) := by
  rw [isNowhereDenseClass_iff]
  intro d
  refine ⟨2, by norm_num, fun V G hG => ⟨fun M => ?_⟩⟩
  subst hG
  obtain ⟨v, -, v', -, h⟩ := M.exists_adj (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp)
  exact (bot_adj v v').mp h

/-- The class of complete graphs is not nowhere dense. -/
example : ¬ IsNowhereDenseClass.{0} fun V G => G = (⊤ : SimpleGraph V) := by
  rw [isNowhereDenseClass_iff]
  intro h
  obtain ⟨m, -, hm⟩ := h 0
  obtain ⟨M⟩ := nonempty_depthMinorModel_zero_iff.mpr (IsContained.refl (⊤ : SimpleGraph (Fin m)))
  exact (hm (Fin m) ⊤ rfl).false M

end MathlibExtTest.Combinatorics.SimpleGraph.NowhereDenseClasses
