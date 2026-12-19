/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.VertexImprovement
import Mathlib.Order.Filter.Extr
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis.Convex.LPBasic Function Set

namespace MathlibExtTest.Analysis.Convex.VertexImprovement

private abbrev Vec := Fin 3 → ℝ
private def mass : Vec →ₗ[ℝ] ℝ :=
  (LinearMap.proj 0 : Vec →ₗ[ℝ] ℝ) + LinearMap.proj 1 + LinearMap.proj 2
private def score : Vec →ₗ[ℝ] ℝ := LinearMap.proj 2
private abbrev feasible : Set Vec := {x | 0 ≤ x ∧ mass x = 1}
private noncomputable def start : Vec := ![1 / 2, 1 / 2, 0]
private def best : Vec := ![0, 0, 1]

private theorem initial : start ∈ feasible := by
  refine ⟨fun i => ?_, ?_⟩
  · fin_cases i <;> norm_num [start]
  · norm_num [mass, start]

private theorem upper : 1 ∈ upperBounds (score '' feasible) := by
  rintro _ ⟨x, ⟨hx, he⟩, rfl⟩
  change x 0 + x 1 + x 2 = 1 at he
  change x 2 ≤ 1
  rw [← he]
  exact le_add_of_nonneg_left (add_nonneg (hx 0) (hx 1))

-- The global maximum 1 is attained, yet the starting face has third coordinate zero.
-- The theorem finds a vertex of the full triangle that remains on that face and scores 0.
example : IsMaxOn score feasible best ∧ best ∈ feasible ∧
    ∃ y ∈ extremePoints ℝ feasible, support y ⊆ support start ∧ score y = 0 := by
  refine ⟨isMaxOn_iff.mpr (fun x hx => upper ⟨x, hx, rfl⟩), ⟨fun i => ?_, ?_⟩, ?_⟩
  · fin_cases i <;> norm_num [best]
  · norm_num [mass, best]
  · obtain ⟨y, hy, _, hs⟩ := exists_extremePoint_improvement_subset_support mass score 1
      initial.1 initial.2 ⟨1, upper⟩
    exact ⟨y, hy, hs, notMem_support.mp fun h => (hs h : start 2 ≠ 0) rfl⟩

-- The start is not a vertex. The one-step theorem must remove a positive coordinate even
-- though strict objective improvement on this face is impossible.
example : ∃ y ∈ feasible, support y ⊂ support start ∧ score y = score start := by
  have hn : start ∉ extremePoints ℝ feasible := by
    intro he
    have hb := (isBasicPt_iff_mem_extremePoints mass 1 initial.1 initial.2).mpr he
    have hd := hb ![1, -1, 0] (by norm_num [mass]) (by
      intro i hi; fin_cases i <;> norm_num [start] at *)
    have := congrFun hd 0
    norm_num at this
  obtain ⟨y, hy, hmy, _, hs⟩ := exists_improvement_ssubset_support mass score 1
    initial.1 initial.2 ⟨1, upper⟩ hn
  exact ⟨y, ⟨hy, hmy⟩, hs, notMem_support.mp fun h => (hs.subset h : start 2 ≠ 0) rfl⟩

end MathlibExtTest.Analysis.Convex.VertexImprovement
