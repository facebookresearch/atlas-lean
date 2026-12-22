/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DeathBirthIsothermal
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for the weak-selection isothermal theorem for death-Birth updating

* A cycle on four vertices with unequal edge weights `1, 2, 1, 2` is isothermal: every weighted
  degree is `3`, `π_i = 1/4`, its remeeting times are all `4` and `N_eff = 4`; a constant family of
  such graphs has `N_eff' = 0`.
* The weighted path `0 - 1 - 2` with weights `1` and `2` is not isothermal; its coalescence times
  `τ_01 = 17/9`, `τ_02 = 8/3`, `τ_12 = 13/9` satisfy Kac's formula `∑_i π_i² τ_i = 1` (from the
  theorem and by direct computation), and `N_eff = 70/27`.
* The cycle on five vertices with unit weights: its fixation probability is tangent at `r = 1` to
  that of the complete graph `K_5`.
-/

namespace DomainsTest.Biology.Ecology.DeathBirthIsothermal

open Filter Topology Asymptotics
open Domains.Biology.Ecology.DeathBirthMoran (fixationProb)
open Domains.Biology.Ecology.DeathBirthWeakSelection
open Domains.Biology.Ecology.DeathBirthIsothermal

/-! ### A weighted isothermal cycle -/

-- The cycle `0 - 1 - 2 - 3 - 0` with weight `1` on the edges `{0, 1}` and `{2, 3}` (where
-- `i + j = 1` in `Fin 4`) and weight `2` on the edges `{1, 2}` and `{3, 0}`.
private noncomputable def wcycle : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if (SimpleGraph.cycleGraph 4).Adj i j then if i + j = 1 then 1 else 2 else 0

private theorem vertexWeight_wcycle (i : Fin 4) : vertexWeight wcycle i = 3 := by
  fin_cases i <;> simp (config := { decide := true }) [vertexWeight, wcycle, Fin.sum_univ_four] <;>
    norm_num

private theorem wcycle_isIsothermal : IsIsothermal wcycle := fun i j =>
  (vertexWeight_wcycle i).trans (vertexWeight_wcycle j).symm

-- Two of its edge weights differ: it is not a graph with unit weights.
example : wcycle 0 1 ≠ wcycle 0 3 := by
  simp (config := { decide := true }) [wcycle]

example : ∀ i, statDist wcycle i = 1 / 4 := by
  have hS : ∑ j, vertexWeight wcycle j ≠ 0 := by
    simp only [vertexWeight_wcycle, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  simpa using (isIsothermal_iff_statDist_eq hS).1 wcycle_isIsothermal

private theorem wcycle_symm : wcycle.IsSymm :=
  Matrix.IsSymm.ext fun i j => by
    simp only [wcycle, Matrix.of_apply, (SimpleGraph.cycleGraph 4).adj_comm i j, add_comm i j]

private theorem wcycle_pos_iff (i j : Fin 4) :
    0 < wcycle i j ↔ (SimpleGraph.cycleGraph 4).Adj i j := by
  by_cases h : (SimpleGraph.cycleGraph 4).Adj i j
  · simp only [wcycle, Matrix.of_apply, h, ite_true, iff_true]
    split_ifs <;> norm_num
  · simp [wcycle, h]

private theorem wcycle_nonneg (i j : Fin 4) : 0 ≤ wcycle i j := by
  by_cases h : (SimpleGraph.cycleGraph 4).Adj i j
  · exact ((wcycle_pos_iff i j).2 h).le
  · simp [wcycle, h]

-- The edges of positive weight are those of the unweighted cycle on four vertices.
private theorem wcycle_connected : (SimpleGraph.fromRel fun i j => 0 < wcycle i j).Connected := by
  have hgraph : (SimpleGraph.fromRel fun i j => 0 < wcycle i j) = SimpleGraph.cycleGraph 4 := by
    ext i j
    rw [SimpleGraph.fromRel_adj, wcycle_pos_iff, wcycle_pos_iff,
      (SimpleGraph.cycleGraph 4).adj_comm j i, or_self]
    exact ⟨And.right, fun h => ⟨h.ne, h⟩⟩
  rw [hgraph]
  exact SimpleGraph.connected_cycleGraph_add_one

private noncomputable def tauWcycle : Fin 4 → Fin 4 → ℝ :=
  ![![0, 4, 9 / 2, 5 / 2], ![4, 0, 5 / 2, 9 / 2], ![9 / 2, 5 / 2, 0, 4], ![5 / 2, 9 / 2, 4, 0]]

private theorem tauWcycle_spec : IsCoalescenceTime wcycle tauWcycle := by
  constructor
  · intro i
    fin_cases i <;> simp [tauWcycle]
  · intro i j hij
    simp only [transProb, vertexWeight_wcycle]
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | (simp (config := { decide := true }) [tauWcycle, wcycle, Fin.sum_univ_four]; norm_num)

-- `N_eff = N`, from the isothermal theorem.
example : effectivePopSize wcycle tauWcycle = 4 := by
  have hpos : ∀ i, 0 < vertexWeight wcycle i := fun i => by rw [vertexWeight_wcycle]; norm_num
  simpa using effectivePopSize_eq_of_isIsothermal (by norm_num) wcycle_symm hpos
    wcycle_isIsothermal tauWcycle_spec

example : ∀ i, remeetingTime wcycle tauWcycle i = 4 := by
  intro i
  simp only [remeetingTime, transProb, vertexWeight_wcycle]
  fin_cases i <;> simp (config := { decide := true }) [wcycle, tauWcycle, Fin.sum_univ_four] <;>
    norm_num

-- A constant family of isothermal graphs: the derivative `-∑_i τ_i π_i'(0)` vanishes.
example : HasDerivAt (fun _ : ℝ => effectivePopSize wcycle tauWcycle) 0 0 := by
  have h := (hasDerivAt_effectivePopSize_of_isIsothermal (N := 4) (by norm_num) (fun _ => wcycle)
    (fun _ => tauWcycle) (fun _ _ => differentiableAt_const _) (Eventually.of_forall fun _ =>
      wcycle_symm) wcycle_nonneg wcycle_connected wcycle_isIsothermal
    (Eventually.of_forall fun _ => tauWcycle_spec)).1
  simpa using h

/-! ### A weighted path, which is not isothermal -/

-- The path `0 - 1 - 2`: the edge `{i, i + 1}` has weight `i + 1`.
private noncomputable def wpath : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val ∨ j.val + 1 = i.val then (max i.val j.val : ℝ) else 0

example : ¬ IsIsothermal wpath := by
  intro h
  have := h 0 1
  norm_num [wpath, Fin.sum_univ_three] at this

private theorem wpath_symm : wpath.IsSymm :=
  Matrix.IsSymm.ext fun i j => by simp only [wpath, Matrix.of_apply, or_comm, max_comm]

private noncomputable def tauWpath : Fin 3 → Fin 3 → ℝ :=
  ![![0, 17 / 9, 8 / 3], ![17 / 9, 0, 13 / 9], ![8 / 3, 13 / 9, 0]]

private theorem tauWpath_spec : IsCoalescenceTime wpath tauWpath := by
  constructor
  · intro i
    fin_cases i <;> simp [tauWpath]
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd rfl hij
      | norm_num [tauWpath, transProb, vertexWeight, wpath, Fin.sum_univ_three]

-- Kac's formula from the theorem, and by direct computation.
example : ∑ i, statDist wpath i ^ 2 * remeetingTime wpath tauWpath i = 1 :=
  sum_statDist_sq_mul_remeetingTime (by norm_num) wpath_symm
    (fun i => by fin_cases i <;> norm_num [vertexWeight, wpath, Fin.sum_univ_three]) tauWpath_spec

example : ∑ i, statDist wpath i ^ 2 * remeetingTime wpath tauWpath i = 1 := by
  norm_num [statDist, remeetingTime, transProb, vertexWeight, wpath, tauWpath,
    Fin.sum_univ_three]

example : effectivePopSize wpath tauWpath = 70 / 27 := by
  norm_num [effectivePopSize, statDist, remeetingTime, transProb, vertexWeight, wpath, tauWpath,
    Fin.sum_univ_three]

/-! ### The cycle on five vertices -/

example : (fun δ => fixationProb ((SimpleGraph.cycleGraph 5).adjMatrix ℝ) (1 + δ) -
    fixationProb ((SimpleGraph.completeGraph (Fin 5)).adjMatrix ℝ) (1 + δ)) =O[𝓝 0]
      fun δ => δ ^ 2 := by
  refine (fixationProb_weakSelection_of_isIsothermal (by norm_num) _ (fun i j => ?_)
    (SimpleGraph.isSymm_adjMatrix _) (fun i => by simp) ?_
    (isIsothermal_adjMatrix_cycleGraph 5)).2
  · by_cases h : (SimpleGraph.cycleGraph 5).Adj i j <;> simp [h]
  · rw [fromRel_pos_adjMatrix]
    exact SimpleGraph.connected_cycleGraph_add_one

end DomainsTest.Biology.Ecology.DeathBirthIsothermal
