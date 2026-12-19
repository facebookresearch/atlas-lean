/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.FairDivision.FullyLabelledCake
import MathlibExtTest.GameTheory.FairDivision.CutAndChoose
import Mathlib.Tactic

/-! # Tests for fully labelled cake partitions -/

open Set MeasureTheory
open MathlibExt.GameTheory.FairDivision.FullyLabelledCake
open MathlibExt.GameTheory.FairDivision.RobertsonWebb (RWValuation)
open MathlibExtTest.GameTheory.FairDivision.CutAndChoose (unif)

-- A zero middle length gives a singleton between the two nondegenerate pieces. It has no
-- value, even though it belongs to all three closed intervals.
example :
    let x := WithLp.toLp 2 (![1 / 4, 0, 3 / 4] : Fin 3 → ℝ)
    piece x 0 = Icc 0 (1 / 4) ∧ piece x 1 = {1 / 4} ∧ piece x 2 = Icc (1 / 4) 1 ∧
      unif.measure.real (piece x 1) = 0 := by
  intro x
  have h₀ : piece x 0 = Icc 0 (1 / 4) := by
    norm_num [piece, cut, Finset.sum_filter, Fin.sum_univ_three, x]
  have h₁ : piece x 1 = {1 / 4} := by
    norm_num [piece, cut, Finset.sum_filter, Fin.sum_univ_three, x]
  have h₂ : piece x 2 = Icc (1 / 4) 1 := by
    norm_num [piece, cut, Finset.sum_filter, Fin.sum_univ_three, x]
  refine ⟨h₀, h₁, h₂, ?_⟩
  have := unif.nullSingleton
  simp [h₁, measureReal_def]

-- Vertex 0 is owned by player 1, vertex 1 by player 0; each vertex labels its own index.
-- Both players therefore receive the opposite-indexed piece, at *both* choices of partition.
example (V : Fin 2 → RWValuation) {ε : ℝ} (hε : 0 < ε) : ∃ η > 0,
    ∀ S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 2)) 1,
      (∀ v j, 0 ≤ S.points v j) → (∀ v, ∑ j, S.points v j = 1) →
      Metric.diam S.closedInterior < η →
      (V 1).measure.real (piece (S.points 0) 1) ≤ (V 1).measure.real (piece (S.points 0) 0) →
      (V 0).measure.real (piece (S.points 1) 0) ≤ (V 0).measure.real (piece (S.points 1) 1) →
      ∀ w, (V 0).measure.real (piece (S.points w) 0) ≤ (V 0).measure.real (piece (S.points w) 1) + ε ∧
        (V 1).measure.real (piece (S.points w) 1) ≤ (V 1).measure.real (piece (S.points w) 0) + ε := by
  obtain ⟨η, hη, h⟩ := fully_labelled_simplex_envy_bound V hε
  refine ⟨η, hη, ?_⟩
  intro S hx hs hdiam h₀ h₁
  let O := Equiv.swap (0 : Fin 2) 1
  obtain ⟨π, hπ, he⟩ := h S hx hs hdiam O id O.injective Function.surjective_id (by
    intro v j
    fin_cases v <;> fin_cases j <;> simp_all [O])
  have e₀ : π 0 = 1 := by simpa [O] using hπ 1
  have e₁ : π 1 = 0 := by simpa [O] using hπ 0
  intro w
  simpa [e₀, e₁] using And.intro ((he w).2.2 0 1) ((he w).2.2 1 0)
