/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.EqualGrowthDynamics
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Coexistence, exclusion of axis starts, and the coordination threshold -/

open Matrix Filter Topology
open MathlibExt.Biology.Demography.LifeTable
open Domains.Biology.Ecology.DensityGame
open Domains.Biology.Ecology.EqualGrowthDensityGame

namespace DomainsTest.Biology.Ecology.EqualGrowthDynamics

private def A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, 1]

private theorem posA : ∀ i j, 0 < A i j := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [A]

example : mixed A = ![3/4, 3/4] ∧ field (fun _ => 1) A (mixed A) = 0 := by
  refine ⟨?_, (interior_equilibrium zero_lt_one posA (Or.inl (by norm_num [A]))).2.1⟩
  funext i
  fin_cases i <;> norm_num [mixed, slope, A]

-- Both an interior start and a stationary boundary start are legitimate density paths.
example : ∃ x, DensityPath 1 A x ∧ x 0 = ![1, 2] ∧ Tendsto x atTop (𝓝 (mixed A)) := by
  have h : IsValidPopulation (![1, 2] : Fin 2 → ℝ) := by
    constructor
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_two]
  obtain ⟨x, h0, hs⟩ := exists_density zero_lt_one posA h
  have hx : DensityPath 1 A x := ⟨by rwa [h0], hs⟩
  exact ⟨x, hx, h0, ((coexistence zero_lt_one posA (by norm_num [A]) (by norm_num [A])).2
    x hx).mpr (by norm_num [h0])⟩

example : ∃ x, DensityPath 1 A x ∧ x 0 = ![1, 0] ∧ ¬ Tendsto x atTop (𝓝 (mixed A)) := by
  let v : Fin 2 → ℝ := ![1, 0]
  have hv : IsValidPopulation v := by
    constructor
    · intro i; fin_cases i <;> norm_num [v]
    · norm_num [v, Fin.sum_univ_two]
  have he : field (fun _ => 1) A v = 0 := by
    funext i
    fin_cases i <;> norm_num [v, field_apply, mulVec, dotProduct, A, Fin.sum_univ_two]
  have hx : DensityPath 1 A (fun _ => v) := by
    refine ⟨hv, fun t _ => ?_⟩
    rw [he]
    exact hasDerivAt_const ..
  refine ⟨_, hx, rfl, fun ht => ?_⟩
  have h := ((coexistence zero_lt_one posA (by norm_num [A]) (by norm_num [A])).2 _ hx).mp ht
  norm_num [v] at h

private def B : Matrix (Fin 2) (Fin 2) ℝ := !![3, 1; 2, 4]

example (x) (hx : DensityPath 1 B x) (h : populationShare (x 0) 0 < 3/4) :
    Tendsto x atTop (𝓝 (Pi.single 1 (4 : ℝ))) := by
  have hp : ∀ i j, 0 < B i j := by intro i j; fin_cases i <;> fin_cases j <;> norm_num [B]
  have hd := (bistability zero_lt_one hp (by norm_num [B]) (by norm_num [B])).2.2 x hx
  exact hd.1 (by norm_num [threshold, slope, B]; linarith)

end DomainsTest.Biology.Ecology.EqualGrowthDynamics
