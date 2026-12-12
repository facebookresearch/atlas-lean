/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActivityDrivenSIS
import MathlibExt.LinearAlgebra.Matrix.MMatrix
import MathlibExt.LinearAlgebra.Matrix.ShiftedResolvent
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for the DBMF threshold of the activity-driven SIS epidemic

Witnesses for `dbmf_threshold` and the declarations derived beside it, all on `n = 3` nodes:

* two classes of degrees `1` and `2`, fractions `1/2` and `1/2`, `π_S = (1/2, 1)`,
  `π_X = (8/9, 1/4)` and `β = 8/49` satisfy every hypothesis, with
  `β n (d_avg + d_max) / (n - 1) = 6/7` and `B = [[1/7, 3/28], [12/49, 12/49]]`;
  * for `δ = 1/7`, `F = [[1, 3/28], [12/49, 54/49]]` has `ρ(F) ≥ 31/28 > 1`, the endemic
    equilibrium is `(1/2, 2/3)`; as `δ + β (d_avg + d_max) = 5/7 ≤ 1`, it is locally
    asymptotically stable relative to the box and in `ℝ²`, and as
    `δ + β n (d_avg + d_max) / (n - 1) = 1`, the orbit from `(1, 0)` tends to it; every
    equilibrium in the box has coordinates less than `1`;
  * for `δ = 0`, the map fixes `(1, 1)`, so `dbmf_equilibrium_lt_one` needs `δ ≠ 0`;
  * for `δ = 1/2`, `F = [[9/14, 3/28], [12/49, 73/98]]` has row sums `3/4` and `97/98`, so
    `ρ(F) ≤ 1`; `0` is the only equilibrium in the box, and the orbit from `(1, 1)` tends to `0`;
* the critical case `ρ(F) = 1`: one class of degree `1`, `π = 1`, `β = 1/9` and `δ = 1/4` give
  `F = (1)` and the map `x ↦ x - x² / 4`; `0` is locally asymptotically stable relative to
  `[0, 1]` and every orbit from `[0, 1]` tends to `0`, but along the orbit from a negative state
  `-a` the coordinate is at most `-a - k a² / 4`, so `0` is not Lyapunov stable in `ℝ`;
* the source's conditions do not keep the box invariant, which is why the invariance of the box,
  and what rests on it, are not clauses of `dbmf_threshold`: one class of degree `1` and `π = 1`,
  with `β = 1/2` and `δ = 1/10000`, give `β (d_avg + d_max) = 1` and
  `β n (d_avg + d_max) / (n - 1) = 3/2`, and the map sends `9/10` to `1.00116 > 1`; with
  `β = 999/2000` and `δ = 1/1000`, `δ + β (d_avg + d_max) = 1` and the map sends `17/18` to
  `32079/32000 > 1`, while the endemic equilibrium is still locally asymptotically stable in `ℝ`
  by `dbmf_endemic_stable`, although `δ + β n (d_avg + d_max) / (n - 1) = 2999/2000 > 1`;
* a class with no nodes: classes of degrees `1` and `2` with fractions `1` and `0`, `π = 1`,
  `β = 1/9` and `δ = 1/8` satisfy every hypothesis of `dbmf_endemic_attracts` but `m_d > 0`;
  `ρ(F) ≥ 9/8 > 1`, `(1/2, 4/7)` is an equilibrium, and the orbit from `(0, 1/2)` is
  `(0, (7/8)^k / 2)`, which tends to `0`;
* an equilibrium outside the box: classes of degrees `1` and `2` with fractions `1/2` and `1/2`,
  `π = 1`, `β = 1/9` and `δ = 1/4` satisfy every hypothesis and the conditions on the row sums
  (`7/12 ≤ 1` and `5/6 ≤ 1`), with `ρ(F) ≥ 25/24 > 1`; besides `0` and the endemic equilibrium in
  `(0, 1)²` (`dbmf_equilibrium_lt_one`), the map fixes `(-5, 5/2)`, so it has at least three
  equilibria in `ℝ²`.
-/

open Filter Set Matrix
open scoped Topology

namespace DomainsTest.Biology.Epidemiology.ActivityDrivenSIS

open Domains.Biology.Epidemiology.ActivityDrivenSIS
open Domains.Biology.Epidemiology.ActivityDrivenSIS.Parameters

/-! ### Two classes of degrees `1` and `2` -/

-- Two classes on `n = 3` nodes, of degrees `1` and `2` with fractions `1/2` and `1/2`,
-- `π_S = (1/2, 1)`, `π_X = (8/9, 1/4)`, `β = 8/49` and recovery probability `δ`.
private noncomputable def dbmfTwo (δ : ℝ) : Parameters (Fin 2) where
  n := 3
  β := 8 / 49
  δ := δ
  deg := ![1, 2]
  m := ![1 / 2, 1 / 2]
  πS := ![1 / 2, 1]
  πX := ![8 / 9, 1 / 4]

-- Its matrix `B`, for every `δ`.
private theorem dbmfTwo_infectionMatrix (δ : ℝ) :
    (dbmfTwo δ).infectionMatrix = !![1 / 7, 3 / 28; 12 / 49, 12 / 49] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [infectionMatrix, degFrac, dbmfTwo] <;> norm_num

-- Its condition `β n (d_avg + d_max) / (n - 1) = 6/7`, for every `δ`.
private theorem dbmfTwo_row (δ : ℝ) :
    (dbmfTwo δ).β * (dbmfTwo δ).n * ((dbmfTwo δ).avgDegree + (dbmfTwo δ).maxDegree) /
      ((dbmfTwo δ).n - 1) = 6 / 7 := by
  have h1 : (dbmfTwo δ).avgDegree = 3 / 2 := by
    norm_num [dbmfTwo, avgDegree, Fin.sum_univ_two]
  have h2 : (dbmfTwo δ).maxDegree = 2 := rfl
  rw [h1, h2]
  norm_num [dbmfTwo]

-- Its threshold matrix, for every `δ`.
private theorem dbmfTwo_thresholdMatrix (δ : ℝ) :
    (dbmfTwo δ).thresholdMatrix = !![1 - δ + 1 / 7, 3 / 28; 12 / 49, 1 - δ + 12 / 49] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [thresholdMatrix, dbmfTwo_infectionMatrix] <;> simp [dbmfTwo]

-- The hypotheses of `dbmf_threshold` for the two-class parameters with `0 < δ ≤ 1`, in its order,
-- and the condition `β n (d_avg + d_max) / (n - 1) ≤ 1`.
private theorem dbmfTwo_hyps {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < (dbmfTwo δ).δ ∧ (dbmfTwo δ).δ ≤ 1 ∧ 0 < (dbmfTwo δ).β ∧
      (∀ d, 0 < (dbmfTwo δ).πS d ∧ (dbmfTwo δ).πS d ≤ 1) ∧
      (∀ d, 0 < (dbmfTwo δ).πX d ∧ (dbmfTwo δ).πX d ≤ 1) ∧ (∀ d, 0 < (dbmfTwo δ).m d) ∧
      ∑ d, (dbmfTwo δ).m d = 1 ∧ (∀ d, (dbmfTwo δ).deg d < (dbmfTwo δ).n) ∧
      (dbmfTwo δ).β * (dbmfTwo δ).n * ((dbmfTwo δ).avgDegree + (dbmfTwo δ).maxDegree) /
        ((dbmfTwo δ).n - 1) ≤ 1 := by
  refine ⟨hδ, hδ1, by norm_num [dbmfTwo], fun d => ?_, fun d => ?_, fun d => ?_, ?_, fun d => ?_,
    by rw [dbmfTwo_row]; norm_num⟩
  · fin_cases d <;> norm_num [dbmfTwo]
  · fin_cases d <;> norm_num [dbmfTwo]
  · fin_cases d <;> norm_num [dbmfTwo]
  · norm_num [dbmfTwo, Fin.sum_univ_two]
  · fin_cases d <;> simp [dbmfTwo]

-- `(1/2, 2/3)` is an equilibrium for `δ = 1/7`.
private theorem dbmfTwo_endemic :
    (dbmfTwo (1 / 7)).dbmfMap ![1 / 2, 2 / 3] = ![1 / 2, 2 / 3] := by
  ext i
  fin_cases i <;> simp only [dbmfMap, dbmfTwo_infectionMatrix] <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two, dbmfTwo] <;> norm_num

-- For `δ = 1/7`, `ρ(F) ≥ 31/28 > 1`: `F (1, 1) = (31/28, 66/49) ≥ (31/28) (1, 1)`.
private theorem dbmfTwo_one_lt_rho :
    1 < spectralRadius ℂ ((dbmfTwo (1 / 7)).thresholdMatrix.map (algebraMap ℝ ℂ)) := by
  refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 31 / 28)) ?_
  refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) (fun i j => ?_)
    (fun _ => zero_le_one) (fun h => ?_) (by norm_num) (fun i => ?_)
  · rw [dbmfTwo_thresholdMatrix]
    fin_cases i <;> fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this
  · rw [dbmfTwo_thresholdMatrix]
    fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- For `δ = 1/7`, above the threshold, `dbmf_threshold` makes `(1/2, 2/3)` the endemic
equilibrium, and as `δ + β n (d_avg + d_max) / (n - 1) = 1`, `dbmf_endemic_attracts` makes the
orbit from `(1, 0)` tend to it. -/
example : (∀ x ∈ Icc (0 : Fin 2 → ℝ) 1,
      (dbmfTwo (1 / 7)).dbmfMap x = x ↔ x = 0 ∨ x = ![1 / 2, 2 / 3]) ∧
    Tendsto (fun k => (dbmfTwo (1 / 7)).dbmfMap^[k] ![1, 0]) atTop (𝓝 ![1 / 2, 2 / 3]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := dbmfTwo_hyps (by norm_num : (0 : ℝ) < 1 / 7)
    (by norm_num)
  obtain ⟨xs, -, -, hfix, -⟩ := (dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8).2 dbmfTwo_one_lt_rho
  have hbox : ![(1 : ℝ) / 2, 2 / 3] ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    constructor <;> intro i <;> fin_cases i <;> norm_num
  have hne : ![(1 : ℝ) / 2, 2 / 3] ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  have hxs : ![(1 : ℝ) / 2, 2 / 3] = xs := ((hfix _ hbox).1 dbmfTwo_endemic).resolve_left hne
  have hE : (dbmfTwo (1 / 7)).δ + (dbmfTwo (1 / 7)).β * (dbmfTwo (1 / 7)).n *
      ((dbmfTwo (1 / 7)).avgDegree + (dbmfTwo (1 / 7)).maxDegree) /
        ((dbmfTwo (1 / 7)).n - 1) ≤ 1 := by
    rw [dbmfTwo_row]
    norm_num [dbmfTwo]
  refine ⟨by rw [hxs]; exact hfix, ?_⟩
  refine dbmf_endemic_attracts _ h1 h2 h3 h4 h5 h6 h7 h8 hE hbox hne dbmfTwo_endemic _ ?_
    fun h => ?_
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  · have := congrFun h 0
    norm_num at this

-- For `δ = 1/7`, the source's condition `δ + β (d_avg + d_max) ≤ 1` holds: its left side is `5/7`.
private theorem dbmfTwo_srcExtra :
    (dbmfTwo (1 / 7)).δ + (dbmfTwo (1 / 7)).β *
      ((dbmfTwo (1 / 7)).avgDegree + (dbmfTwo (1 / 7)).maxDegree) ≤ 1 := by
  have h1 : (dbmfTwo (1 / 7)).avgDegree = 3 / 2 := by
    norm_num [dbmfTwo, avgDegree, Fin.sum_univ_two]
  have h2 : (dbmfTwo (1 / 7)).maxDegree = 2 := rfl
  rw [h1, h2]
  norm_num [dbmfTwo]

/-- For `δ = 1/7`, as `δ + β (d_avg + d_max) = 5/7 ≤ 1`, `dbmf_threshold` makes the endemic
equilibrium `(1/2, 2/3)` locally asymptotically stable relative to the box: Lyapunov stable
relative to the box, and attracting the orbits from the states of the box near it. -/
example : (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, ‖x - ![1 / 2, 2 / 3]‖ < η →
      ∀ k, ‖(dbmfTwo (1 / 7)).dbmfMap^[k] x - ![1 / 2, 2 / 3]‖ < ε) ∧
    ∃ η > 0, ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, ‖x - ![1 / 2, 2 / 3]‖ < η →
      Tendsto (fun k => (dbmfTwo (1 / 7)).dbmfMap^[k] x) atTop (𝓝 ![1 / 2, 2 / 3]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := dbmfTwo_hyps (by norm_num : (0 : ℝ) < 1 / 7)
    (by norm_num)
  obtain ⟨xs, -, -, hfix, hloc⟩ := (dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8).2 dbmfTwo_one_lt_rho
  have hbox : ![(1 : ℝ) / 2, 2 / 3] ∈ Icc (0 : Fin 2 → ℝ) 1 := by
    constructor <;> intro i <;> fin_cases i <;> norm_num
  have hne : ![(1 : ℝ) / 2, 2 / 3] ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num at this
  have hxs : ![(1 : ℝ) / 2, 2 / 3] = xs := ((hfix _ hbox).1 dbmfTwo_endemic).resolve_left hne
  rw [hxs]
  exact hloc dbmfTwo_srcExtra

/-- For `δ = 1/7`, as `δ + β (d_avg + d_max) = 5/7 ≤ 1`, `dbmf_endemic_stable` makes the endemic
equilibrium `(1/2, 2/3)` locally asymptotically stable in `ℝ²`: Lyapunov stable for perturbations
anywhere in `ℝ²`, and attracting every orbit from a ball around it. -/
example : (∀ ε > 0, ∃ η > 0, ∀ x : Fin 2 → ℝ, ‖x - ![1 / 2, 2 / 3]‖ < η →
      ∀ k, ‖(dbmfTwo (1 / 7)).dbmfMap^[k] x - ![1 / 2, 2 / 3]‖ < ε) ∧
    ∃ η > 0, ∀ x : Fin 2 → ℝ, ‖x - ![1 / 2, 2 / 3]‖ < η →
      Tendsto (fun k => (dbmfTwo (1 / 7)).dbmfMap^[k] x) atTop (𝓝 ![1 / 2, 2 / 3]) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, -⟩ := dbmfTwo_hyps (by norm_num : (0 : ℝ) < 1 / 7)
    (by norm_num)
  refine dbmf_endemic_stable _ h1 h2 h3 h4 h5 h6 h7 h8 dbmfTwo_srcExtra ?_ (fun h => ?_)
    dbmfTwo_endemic
  · constructor <;> intro i <;> fin_cases i <;> norm_num
  · have := congrFun h 0
    norm_num at this

/-- For `δ = 1/7`, `dbmf_equilibrium_lt_one` puts every equilibrium in the box in `[0, 1)²`. -/
example : ∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, (dbmfTwo (1 / 7)).dbmfMap x = x → ∀ d, x d < 1 :=
  fun _ hx hfx => dbmf_equilibrium_lt_one _ (by norm_num [dbmfTwo]) hx hfx

/-- For `δ = 0`, the map fixes `(1, 1)`, which has coordinates equal to `1`: so
`dbmf_equilibrium_lt_one` needs `δ ≠ 0`. -/
example : (dbmfTwo 0).dbmfMap 1 = 1 := by
  ext i
  simp [dbmfMap, dbmfTwo]

-- For `δ = 1/2`, `ρ(F) ≤ 1`: the rows of the nonnegative `F = [[9/14, 3/28], [12/49, 73/98]]`
-- sum to `3/4` and `97/98`.
private theorem dbmfTwo_rho_le_one :
    spectralRadius ℂ ((dbmfTwo (1 / 2)).thresholdMatrix.map (algebraMap ℝ ℂ)) ≤ 1 := by
  rw [dbmfTwo_thresholdMatrix]
  refine MathlibExt.LinearAlgebra.Matrix.ShiftedResolvent.spectralRadius_le_one_of_rowSum_le_one
    (fun i j => ?_) fun i => ?_
  · fin_cases i <;> fin_cases j <;> norm_num
  · fin_cases i <;> norm_num [Fin.sum_univ_two]

/-- For `δ = 1/2`, below the threshold, `dbmf_threshold` makes `0` the only equilibrium in the box,
and `dbmf_disease_free_attracts` makes the orbit from `(1, 1)` tend to `0`. -/
example : (∀ x ∈ Icc (0 : Fin 2 → ℝ) 1, (dbmfTwo (1 / 2)).dbmfMap x = x ↔ x = 0) ∧
    Tendsto (fun k => (dbmfTwo (1 / 2)).dbmfMap^[k] 1) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := dbmfTwo_hyps (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  exact ⟨((dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8).1 dbmfTwo_rho_le_one).1,
    dbmf_disease_free_attracts _ h1 h2 h3 h4 h5 h6 h7 h8 h9 dbmfTwo_rho_le_one 1
      ⟨zero_le_one, le_rfl⟩⟩

/-! ### The critical case `ρ(F) = 1` -/

-- One class on `n = 3` nodes, of degree `1`, with `π_S = π_X = 1`, `β = 1/9` and `δ = 1/4`.
private noncomputable def dbmfCrit : Parameters (Fin 1) where
  n := 3
  β := 1 / 9
  δ := 1 / 4
  deg := ![1]
  m := ![1]
  πS := ![1]
  πX := ![1]

-- Its matrix `B` is `[[1/4]]`.
private theorem dbmfCrit_infectionMatrix : dbmfCrit.infectionMatrix = !![1 / 4] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [infectionMatrix, degFrac, dbmfCrit]
  norm_num

-- In its one coordinate the map is `x ↦ x - x² / 4`.
private theorem dbmfCrit_dbmfMap (x : Fin 1 → ℝ) : dbmfCrit.dbmfMap x 0 = x 0 - x 0 ^ 2 / 4 := by
  simp only [dbmfMap, dbmfCrit_infectionMatrix]
  simp [mulVec, dotProduct, dbmfCrit]
  ring

-- Its threshold matrix is `F = [[1]]`, so `ρ(F) = 1`.
private theorem dbmfCrit_rho_eq_one :
    spectralRadius ℂ (dbmfCrit.thresholdMatrix.map (algebraMap ℝ ℂ)) = 1 := by
  have hF : dbmfCrit.thresholdMatrix = !![1] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [thresholdMatrix, dbmfCrit_infectionMatrix]
    simp [dbmfCrit]
  rw [hF]
  refine le_antisymm
    (MathlibExt.LinearAlgebra.Matrix.ShiftedResolvent.spectralRadius_le_one_of_rowSum_le_one
      (fun i j => by fin_cases i; fin_cases j; simp) fun i => by fin_cases i; simp) ?_
  · have := le_spectralRadius_of_smul_le_mulVec (K := !![(1 : ℝ)]) (z := fun _ => 1)
      (fun i j => by fin_cases i; fin_cases j; simp) (fun _ => zero_le_one)
      (fun h => by simpa using congrFun h 0) zero_le_one (fun i => by fin_cases i; simp)
    simpa using this

-- The hypotheses of `dbmf_threshold` for the critical parameters, in its order, and the condition
-- `β n (d_avg + d_max) / (n - 1) ≤ 1`.
private theorem dbmfCrit_hyps :
    0 < dbmfCrit.δ ∧ dbmfCrit.δ ≤ 1 ∧ 0 < dbmfCrit.β ∧
      (∀ d, 0 < dbmfCrit.πS d ∧ dbmfCrit.πS d ≤ 1) ∧ (∀ d, 0 < dbmfCrit.πX d ∧ dbmfCrit.πX d ≤ 1) ∧
      (∀ d, 0 < dbmfCrit.m d) ∧ ∑ d, dbmfCrit.m d = 1 ∧ (∀ d, dbmfCrit.deg d < dbmfCrit.n) ∧
      dbmfCrit.β * dbmfCrit.n * (dbmfCrit.avgDegree + dbmfCrit.maxDegree) /
        (dbmfCrit.n - 1) ≤ 1 := by
  have h1 : dbmfCrit.avgDegree = 1 := by norm_num [dbmfCrit, avgDegree]
  have h2 : dbmfCrit.maxDegree = 1 := rfl
  refine ⟨by norm_num [dbmfCrit], by norm_num [dbmfCrit], by norm_num [dbmfCrit], fun d => ?_,
    fun d => ?_, fun d => ?_, by norm_num [dbmfCrit], fun d => ?_, ?_⟩
  · fin_cases d; norm_num [dbmfCrit]
  · fin_cases d; norm_num [dbmfCrit]
  · fin_cases d; norm_num [dbmfCrit]
  · fin_cases d; simp [dbmfCrit]
  · rw [h1, h2]
    norm_num [dbmfCrit]

/-- At `ρ(F) = 1`, `dbmf_threshold` makes `0` locally asymptotically stable relative to the box
`[0, 1]`: Lyapunov stable relative to the box, and attracting the orbits from the states of the
box near it; and `dbmf_disease_free_attracts` makes every orbit from the box tend to `0`. -/
example : (∀ ε > 0, ∃ η > 0, ∀ x ∈ Icc (0 : Fin 1 → ℝ) 1, ‖x‖ < η →
      ∀ k, ‖dbmfCrit.dbmfMap^[k] x‖ < ε) ∧
    (∃ η > 0, ∀ x ∈ Icc (0 : Fin 1 → ℝ) 1, ‖x‖ < η →
      Tendsto (fun k => dbmfCrit.dbmfMap^[k] x) atTop (𝓝 0)) ∧
    ∀ x ∈ Icc (0 : Fin 1 → ℝ) 1, Tendsto (fun k => dbmfCrit.dbmfMap^[k] x) atTop (𝓝 0) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := dbmfCrit_hyps
  exact ⟨((dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8).1 dbmfCrit_rho_eq_one.le).2.1,
    ((dbmf_threshold _ h1 h2 h3 h4 h5 h6 h7 h8).1 dbmfCrit_rho_eq_one.le).2.2,
    dbmf_disease_free_attracts _ h1 h2 h3 h4 h5 h6 h7 h8 h9 dbmfCrit_rho_eq_one.le⟩

-- Along the orbit from the negative state `-a`, the coordinate is at most `-a - k a² / 4`.
private theorem dbmfCrit_iterate_le {a : ℝ} (ha : 0 < a) (k : ℕ) :
    (dbmfCrit.dbmfMap^[k] fun _ => -a) 0 ≤ -a - k * a ^ 2 / 4 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', dbmfCrit_dbmfMap]
    set u := (dbmfCrit.dbmfMap^[k] fun _ => -a) 0
    have hu : u ≤ -a := ih.trans (by have := k.cast_nonneg (α := ℝ); nlinarith)
    have : a ^ 2 ≤ u ^ 2 := by nlinarith [mul_nonneg (by linarith : 0 ≤ -u - a) ha.le]
    push_cast
    nlinarith

/-- At `ρ(F) = 1`, `0` is not Lyapunov stable in `ℝ`: arbitrarily close to `0` there are
negative states whose orbits reach norm at least `1`. -/
example : ¬ ∀ ε > 0, ∃ η > 0, ∀ x : Fin 1 → ℝ, ‖x‖ < η → ∀ k, ‖dbmfCrit.dbmfMap^[k] x‖ < ε := by
  intro h
  obtain ⟨η, hη, hst⟩ := h 1 one_pos
  have ha : 0 < η / 2 := half_pos hη
  obtain ⟨k, hk⟩ := exists_nat_gt (4 / (η / 2) ^ 2)
  have hnorm : ‖(fun _ => -(η / 2) : Fin 1 → ℝ)‖ < η := by
    rw [pi_norm_const, norm_neg, Real.norm_eq_abs, abs_of_pos ha]
    linarith
  have h1 := hst _ hnorm k
  have h2 := dbmfCrit_iterate_le ha k
  have h3 := norm_le_pi_norm (dbmfCrit.dbmfMap^[k] fun _ => -(η / 2)) 0
  rw [Real.norm_eq_abs] at h3
  have hk' : 1 < (k : ℝ) * (η / 2) ^ 2 / 4 := by
    rw [div_lt_iff₀ (by positivity)] at hk
    linarith
  have := neg_abs_le ((dbmfCrit.dbmfMap^[k] fun _ => -(η / 2)) 0)
  linarith

/-! ### The source's conditions do not keep the box invariant

So the invariance of the box is `dbmf_mapsTo_box`, under `β n (d_avg + d_max) / (n - 1) ≤ 1`,
and what rests on it is in `dbmf_disease_free_attracts` and `dbmf_endemic_attracts`, not in
`dbmf_threshold`. -/

-- One class on `n = 3` nodes, of degree `1`, with `π_S = π_X = 1`, `β = 1/2` and
-- `δ = 1/10000`.
private noncomputable def dbmfSrc : Parameters (Fin 1) where
  n := 3
  β := 1 / 2
  δ := 1 / 10000
  deg := ![1]
  m := ![1]
  πS := ![1]
  πX := ![1]

-- Its matrix `B` is `[[9/8]]`.
private theorem dbmfSrc_infectionMatrix : dbmfSrc.infectionMatrix = !![9 / 8] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [infectionMatrix, degFrac, dbmfSrc]
  norm_num

/-- Here `β (d_avg + d_max) = 1`, so the source's condition `β (d_avg + d_max) ≤ 1` holds, but the
map sends `9/10` to `1.00116 > 1`; the condition `β n (d_avg + d_max) / (n - 1) ≤ 1` fails, as the
left side is `3/2`. -/
example : dbmfSrc.β * (dbmfSrc.avgDegree + dbmfSrc.maxDegree) = 1 ∧
    dbmfSrc.dbmfMap (fun _ => 9 / 10) 0 = 100116 / 100000 ∧
    dbmfSrc.β * dbmfSrc.n *
      (dbmfSrc.avgDegree + dbmfSrc.maxDegree) / (dbmfSrc.n - 1) =
        3 / 2 := by
  have h1 : dbmfSrc.avgDegree = 1 := by norm_num [dbmfSrc, avgDegree]
  have h2 : dbmfSrc.maxDegree = 1 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, h2]
    norm_num [dbmfSrc]
  · simp only [dbmfMap, dbmfSrc_infectionMatrix]
    simp [mulVec, dotProduct, dbmfSrc]
    norm_num
  · rw [h1, h2]
    norm_num [dbmfSrc]

-- One class on `n = 3` nodes, of degree `1`, with `π_S = π_X = 1`, `β = 999/2000` and
-- `δ = 1/1000`.
private noncomputable def dbmfSrcExtra : Parameters (Fin 1) where
  n := 3
  β := 999 / 2000
  δ := 1 / 1000
  deg := ![1]
  m := ![1]
  πS := ![1]
  πX := ![1]

-- Its matrix `B` is `[[8991/8000]]`.
private theorem dbmfSrcExtra_infectionMatrix : dbmfSrcExtra.infectionMatrix = !![8991 / 8000] := by
  ext i j
  fin_cases i
  fin_cases j
  simp only [infectionMatrix, degFrac, dbmfSrcExtra]
  norm_num

/-- Here `δ + β (d_avg + d_max) = 1`, so even the source's condition for the stability of the
endemic equilibrium holds, but the map sends `17/18` to `32079/32000 > 1`. -/
example : dbmfSrcExtra.δ + dbmfSrcExtra.β * (dbmfSrcExtra.avgDegree + dbmfSrcExtra.maxDegree) = 1 ∧
    dbmfSrcExtra.dbmfMap (fun _ => 17 / 18) 0 = 32079 / 32000 := by
  have h1 : dbmfSrcExtra.avgDegree = 1 := by norm_num [dbmfSrcExtra, avgDegree]
  have h2 : dbmfSrcExtra.maxDegree = 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    norm_num [dbmfSrcExtra]
  · simp only [dbmfMap, dbmfSrcExtra_infectionMatrix]
    simp [mulVec, dotProduct, dbmfSrcExtra]
    norm_num

/-- With these parameters, `ρ(F) ≥ 2 > 1`, so `dbmf_threshold` gives the endemic equilibrium, which
`dbmf_equilibrium_lt_one` puts in `(0, 1)`; and as `δ + β (d_avg + d_max) = 1`,
`dbmf_endemic_stable` makes it locally asymptotically stable in `ℝ`, although the box is not
invariant and `δ + β n (d_avg + d_max) / (n - 1) = 2999/2000 > 1`. -/
example : (∃ xs : Fin 1 → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧
      (∀ ε > 0, ∃ η > 0, ∀ x : Fin 1 → ℝ, ‖x - xs‖ < η →
        ∀ k, ‖dbmfSrcExtra.dbmfMap^[k] x - xs‖ < ε) ∧
      ∃ η > 0, ∀ x : Fin 1 → ℝ, ‖x - xs‖ < η →
        Tendsto (fun k => dbmfSrcExtra.dbmfMap^[k] x) atTop (𝓝 xs)) ∧
    dbmfSrcExtra.δ + dbmfSrcExtra.β * dbmfSrcExtra.n *
      (dbmfSrcExtra.avgDegree + dbmfSrcExtra.maxDegree) / (dbmfSrcExtra.n - 1) = 2999 / 2000 := by
  have h1 : dbmfSrcExtra.avgDegree = 1 := by norm_num [dbmfSrcExtra, avgDegree]
  have h2 : dbmfSrcExtra.maxDegree = 1 := rfl
  have hF : dbmfSrcExtra.thresholdMatrix = !![16983 / 8000] := by
    ext i j
    fin_cases i
    fin_cases j
    simp only [thresholdMatrix, dbmfSrcExtra_infectionMatrix]
    simp [dbmfSrcExtra]
    norm_num
  have hρ : 1 < spectralRadius ℂ (dbmfSrcExtra.thresholdMatrix.map (algebraMap ℝ ℂ)) := by
    rw [hF]
    refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 2)) ?_
    refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) (fun i j => ?_)
      (fun _ => zero_le_one) (fun h => ?_) (by norm_num) (fun i => ?_)
    · fin_cases i
      fin_cases j
      norm_num
    · have := congrFun h 0
      norm_num at this
    · fin_cases i
      norm_num [mulVec, dotProduct]
  obtain ⟨xs, hbox, hpos, hfix, -⟩ := (dbmf_threshold dbmfSrcExtra (by norm_num [dbmfSrcExtra])
    (by norm_num [dbmfSrcExtra]) (by norm_num [dbmfSrcExtra])
    (fun d => by fin_cases d; norm_num [dbmfSrcExtra])
    (fun d => by fin_cases d; norm_num [dbmfSrcExtra])
    (fun d => by fin_cases d; norm_num [dbmfSrcExtra]) (by norm_num [dbmfSrcExtra])
    (fun d => by fin_cases d; simp [dbmfSrcExtra])).2 hρ
  have hfxs : dbmfSrcExtra.dbmfMap xs = xs := (hfix xs hbox).2 (Or.inr rfl)
  have hne : xs ≠ 0 := fun h => by simpa [h] using hpos 0
  refine ⟨⟨xs, fun d => ⟨hpos d,
    dbmf_equilibrium_lt_one _ (by norm_num [dbmfSrcExtra]) hbox hfxs d⟩,
    dbmf_endemic_stable dbmfSrcExtra (by norm_num [dbmfSrcExtra]) (by norm_num [dbmfSrcExtra])
      (by norm_num [dbmfSrcExtra]) (fun d => by fin_cases d; norm_num [dbmfSrcExtra])
      (fun d => by fin_cases d; norm_num [dbmfSrcExtra])
      (fun d => by fin_cases d; norm_num [dbmfSrcExtra]) (by norm_num [dbmfSrcExtra])
      (fun d => by fin_cases d; simp [dbmfSrcExtra]) ?_ hbox hne hfxs⟩, ?_⟩
  · rw [h1, h2]
    norm_num [dbmfSrcExtra]
  · rw [h1, h2]
    norm_num [dbmfSrcExtra]

/-! ### A class with no nodes -/

-- Two classes on `n = 3` nodes, of degrees `1` and `2` with fractions `1` and `0`,
-- `π_S = π_X = 1`, `β = 1/9` and `δ = 1/8`.
private noncomputable def dbmfNodeless : Parameters (Fin 2) where
  n := 3
  β := 1 / 9
  δ := 1 / 8
  deg := ![1, 2]
  m := ![1, 0]
  πS := ![1, 1]
  πX := ![1, 1]

-- Its matrix `B` is `[[1/4, 0], [1/3, 0]]`.
private theorem dbmfNodeless_infectionMatrix :
    dbmfNodeless.infectionMatrix = !![1 / 4, 0; 1 / 3, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [infectionMatrix, degFrac, dbmfNodeless] <;> norm_num

-- In its coordinates the map is `(x₀, x₁) ↦ (7/8 x₀ + (1 - x₀) x₀ / 4,
-- 7/8 x₁ + (1 - x₁) x₀ / 3)`.
private theorem dbmfNodeless_dbmfMap (x : Fin 2 → ℝ) :
    dbmfNodeless.dbmfMap x = ![7 / 8 * x 0 + (1 - x 0) * (x 0 / 4),
      7 / 8 * x 1 + (1 - x 1) * (x 0 / 3)] := by
  ext i
  fin_cases i <;> simp only [dbmfMap, dbmfNodeless_infectionMatrix] <;>
    simp [mulVec, dotProduct, Fin.sum_univ_two, dbmfNodeless] <;> ring

/-- Every hypothesis of `dbmf_endemic_attracts` but `m_d > 0` holds here, with
`β n (d_avg + d_max) / (n - 1) = 1/2` and `δ + β n (d_avg + d_max) / (n - 1) = 5/8`, while the
second class has no nodes. -/
example : 0 < dbmfNodeless.δ ∧ dbmfNodeless.δ ≤ 1 ∧ 0 < dbmfNodeless.β ∧
    (∀ d, 0 < dbmfNodeless.πS d ∧ dbmfNodeless.πS d ≤ 1) ∧
    (∀ d, 0 < dbmfNodeless.πX d ∧ dbmfNodeless.πX d ≤ 1) ∧ dbmfNodeless.m 1 = 0 ∧
    ∑ d, dbmfNodeless.m d = 1 ∧ (∀ d, dbmfNodeless.deg d < dbmfNodeless.n) ∧
    dbmfNodeless.β * dbmfNodeless.n * (dbmfNodeless.avgDegree + dbmfNodeless.maxDegree) /
      (dbmfNodeless.n - 1) = 1 / 2 ∧
    dbmfNodeless.δ + dbmfNodeless.β * dbmfNodeless.n *
      (dbmfNodeless.avgDegree + dbmfNodeless.maxDegree) / (dbmfNodeless.n - 1) = 5 / 8 := by
  have h1 : dbmfNodeless.avgDegree = 1 := by norm_num [dbmfNodeless, avgDegree, Fin.sum_univ_two]
  have h2 : dbmfNodeless.maxDegree = 2 := rfl
  refine ⟨by norm_num [dbmfNodeless], by norm_num [dbmfNodeless], by norm_num [dbmfNodeless],
    fun d => ?_, fun d => ?_, rfl, by norm_num [dbmfNodeless, Fin.sum_univ_two], fun d => ?_, ?_,
    ?_⟩
  · fin_cases d <;> norm_num [dbmfNodeless]
  · fin_cases d <;> norm_num [dbmfNodeless]
  · fin_cases d <;> simp [dbmfNodeless]
  · rw [h1, h2]
    norm_num [dbmfNodeless]
  · rw [h1, h2]
    norm_num [dbmfNodeless]

/-- Here `ρ(F) ≥ 9/8 > 1`, as `F = [[9/8, 0], [1/3, 7/8]]` maps `(3, 4)` to `(9/8) (3, 4)`; the
state `(1/2, 4/7)` is an equilibrium; and the orbit from `(0, 1/2)` is `(0, (7/8)^k / 2)`, which
tends to `0`. -/
example : 1 < spectralRadius ℂ (dbmfNodeless.thresholdMatrix.map (algebraMap ℝ ℂ)) ∧
    dbmfNodeless.dbmfMap ![1 / 2, 4 / 7] = ![1 / 2, 4 / 7] ∧
    Tendsto (fun k => dbmfNodeless.dbmfMap^[k] ![0, 1 / 2]) atTop (𝓝 0) := by
  have hF : dbmfNodeless.thresholdMatrix = !![9 / 8, 0; 1 / 3, 7 / 8] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [thresholdMatrix, dbmfNodeless_infectionMatrix] <;>
      simp [dbmfNodeless] <;> norm_num
  have horbit : ∀ k, dbmfNodeless.dbmfMap^[k] ![0, 1 / 2] = ![0, (7 / 8) ^ k / 2] := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, dbmfNodeless_dbmfMap]
      ext i
      fin_cases i
      · simp
      · simp
        ring
  refine ⟨?_, ?_, ?_⟩
  · refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 9 / 8)) ?_
    rw [hF]
    refine le_spectralRadius_of_smul_le_mulVec (z := ![3, 4]) (fun i j => ?_) (fun i => ?_)
      (fun h => ?_) (by norm_num) (fun i => ?_)
    · fin_cases i <;> fin_cases j <;> norm_num
    · fin_cases i <;> norm_num
    · have := congrFun h 0
      norm_num at this
    · fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
  · rw [dbmfNodeless_dbmfMap]
    ext i
    fin_cases i <;> norm_num
  · simp_rw [horbit]
    have h78 : Tendsto (fun k : ℕ => ((7 : ℝ) / 8) ^ k / 2) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 7 / 8)
        (by norm_num)).div_const 2
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · simp
    · simpa using h78

/-! ### An equilibrium outside the box -/

-- Two classes on `n = 3` nodes, of degrees `1` and `2` with fractions `1/2` and `1/2`,
-- `π_S = π_X = 1`, `β = 1/9` and `δ = 1/4`.
private noncomputable def dbmfOutside : Parameters (Fin 2) where
  n := 3
  β := 1 / 9
  δ := 1 / 4
  deg := ![1, 2]
  m := ![1 / 2, 1 / 2]
  πS := ![1, 1]
  πX := ![1, 1]

-- Its matrix `B` is `[[1/8, 1/6], [1/6, 1/6]]`.
private theorem dbmfOutside_infectionMatrix :
    dbmfOutside.infectionMatrix = !![1 / 8, 1 / 6; 1 / 6, 1 / 6] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [infectionMatrix, degFrac, dbmfOutside] <;> norm_num

-- Its conditions: `β n (d_avg + d_max) / (n - 1) = 7/12`, so with `δ = 1/4` the extra one is
-- `5/6`.
private theorem dbmfOutside_row :
    dbmfOutside.β * dbmfOutside.n * (dbmfOutside.avgDegree + dbmfOutside.maxDegree) /
      (dbmfOutside.n - 1) = 7 / 12 := by
  have h1 : dbmfOutside.avgDegree = 3 / 2 := by
    norm_num [dbmfOutside, avgDegree, Fin.sum_univ_two]
  have h2 : dbmfOutside.maxDegree = 2 := rfl
  rw [h1, h2]
  norm_num [dbmfOutside]

-- `ρ(F) ≥ 25/24 > 1`: `F = [[7/8, 1/6], [1/6, 11/12]]` maps `(1, 1)` to `(25/24, 13/12)`.
private theorem dbmfOutside_one_lt_rho :
    1 < spectralRadius ℂ (dbmfOutside.thresholdMatrix.map (algebraMap ℝ ℂ)) := by
  have hF : dbmfOutside.thresholdMatrix = !![7 / 8, 1 / 6; 1 / 6, 11 / 12] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp only [thresholdMatrix, dbmfOutside_infectionMatrix] <;>
      simp [dbmfOutside] <;> norm_num
  refine lt_of_lt_of_le (ENNReal.one_lt_ofReal.2 (by norm_num : (1 : ℝ) < 25 / 24)) ?_
  rw [hF]
  refine le_spectralRadius_of_smul_le_mulVec (z := fun _ => 1) (fun i j => ?_)
    (fun _ => zero_le_one) (fun h => ?_) (by norm_num) (fun i => ?_)
  · fin_cases i <;> fin_cases j <;> norm_num
  · have := congrFun h 0
    norm_num at this
  · fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]

/-- These parameters satisfy every hypothesis of `dbmf_threshold` and have `ρ(F) > 1`, so the
theorem gives an endemic equilibrium `xs` in the box, which `dbmf_equilibrium_lt_one` puts in
`(0, 1)²`; the conditions on the row sums hold
(`β n (d_avg + d_max) / (n - 1) = 7/12` and `δ + 7/12 = 5/6 ≤ 1`); and the map also fixes `0` and
`(-5, 5/2)`, which is outside the box. So the map has at least three equilibria in `ℝ²`. -/
example : ∃ xs : Fin 2 → ℝ, (∀ d, 0 < xs d ∧ xs d < 1) ∧ dbmfOutside.dbmfMap xs = xs ∧
    dbmfOutside.dbmfMap 0 = 0 ∧ dbmfOutside.dbmfMap ![-5, 5 / 2] = ![-5, 5 / 2] ∧
    ![(-5 : ℝ), 5 / 2] ∉ Icc (0 : Fin 2 → ℝ) 1 ∧
    dbmfOutside.δ + dbmfOutside.β * dbmfOutside.n *
      (dbmfOutside.avgDegree + dbmfOutside.maxDegree) / (dbmfOutside.n - 1) ≤ 1 := by
  have hrow := dbmfOutside_row
  obtain ⟨xs, hbox, hpos, hfix, -⟩ := (dbmf_threshold dbmfOutside (by norm_num [dbmfOutside])
    (by norm_num [dbmfOutside]) (by norm_num [dbmfOutside])
    (fun d => by fin_cases d <;> norm_num [dbmfOutside])
    (fun d => by fin_cases d <;> norm_num [dbmfOutside])
    (fun d => by fin_cases d <;> norm_num [dbmfOutside])
    (by norm_num [dbmfOutside, Fin.sum_univ_two])
    (fun d => by fin_cases d <;> simp [dbmfOutside])).2 dbmfOutside_one_lt_rho
  have hfxs : dbmfOutside.dbmfMap xs = xs := (hfix xs hbox).2 (Or.inr rfl)
  refine ⟨xs, fun d => ⟨hpos d, dbmf_equilibrium_lt_one _ (by norm_num [dbmfOutside]) hbox hfxs d⟩,
    hfxs, (hfix 0 ⟨le_rfl, zero_le_one⟩).2 (Or.inl rfl), ?_, fun h => ?_, ?_⟩
  · ext i
    fin_cases i <;> simp only [dbmfMap, dbmfOutside_infectionMatrix] <;>
      simp [mulVec, dotProduct, Fin.sum_univ_two, dbmfOutside] <;> norm_num
  · have := h.1 0
    norm_num at this
  · rw [hrow]
    norm_num [dbmfOutside]

end DomainsTest.Biology.Epidemiology.ActivityDrivenSIS
