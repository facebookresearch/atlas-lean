/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.Analysis.PDE.EulerReynolds

/-! # Tests for the Euler inclusion, subsolutions and pressure gauge -/

open MathlibExt.Analysis.PDE.EulerReynolds MeasureTheory Matrix Set
open scoped Matrix.Norms.L2Operator ContDiff

-- Planar unit flow in the first coordinate has diagonal stress (1/2, -1/2).
example : ∃ u : symmetricTraceFree 2,
    (EuclideanSpace.single 0 1, u) ∈ unitSpeedStates 2 ∧
    u.val = diagonal ![(1 / 2 : ℝ), -1 / 2] := by
  let A := diagonal ![(1 / 2 : ℝ), -1 / 2]
  have hA : A ∈ symmetricTraceFree 2 := by
    refine ⟨isSymm_diagonal _, ?_⟩
    norm_num [A, trace_diagonal, Fin.sum_univ_two]
  refine ⟨⟨A, hA⟩, ⟨by simp, ?_⟩, rfl⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [A, diagonal_apply, one_apply, vecMulVec_apply, Pi.single_apply]

-- Relaxation admits the origin, but excludes the pressure endpoints.
example : (0 : EuclideanSpace ℝ (Fin 2) × symmetricTraceFree 2) ∉ unitSpeedStates 2 := by
  simp [unitSpeedStates]

example (n : ℕ) : (0, (1 : ℝ)) ∉ openRelaxation n := by
  simp [openRelaxation, interior_prod_eq, interior_Icc]

example {n : ℕ} (hn : 2 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n) × ℝ)}
    (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω) : 0 ∈ subsolutions Ω := by
  refine ⟨ho, hb, contDiff_const, by simp, ?_, fun _ => zero_mem_openRelaxation hn⟩
  simp [IsWeakBalance, locallyIntegrable_const]

-- A constant velocity and zero stress solve the system including both time endpoints.
example (v : EuclideanSpace ℝ (Fin 3)) : IsEulerReynolds 1 (fun _ => v) 0 0 := by
  refine ⟨contDiff_const.contDiffOn, contDiff_const.contDiffOn, contDiff_const.contDiffOn, ?_⟩
  intro t _
  refine ⟨by simp, fun _ => Submodule.zero_mem _, fun x => ⟨by simp, fun i => ?_⟩⟩
  simpa using hasDerivWithinAt_const t (Icc (0 : ℝ) 1) (v i)

-- The pressure gauge rules out a spatially constant nonzero offset.
example : ¬ IsEulerReynolds 1 0 (fun _ => 1) 0 := by
  intro h
  have hmean := (h.2.2.2 0 ⟨le_rfl, zero_le_one⟩).1
  have : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp⟩
  simp at hmean
