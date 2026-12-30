/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.PopulationDynamics.ThreeTypes
import Mathlib.Tactic.NormNum

/-! # Stationarity, paths and weak convergence of the fractions -/

open Domains.Biology.PopulationDynamics.ThreeTypes MeasureTheory ProbabilityTheory Filter Topology
open scoped BoundedContinuousFunction Matrix

-- With one particle, a path from 0 to 2 must go forward around the cycle.
example (a : ℝ) (ha : 0 < a) :
    let x : State 1 := ⟨particle 0, by simp [grid, particle, Pi.single_apply]⟩
    let y : State 1 := ⟨particle 2, by simp [grid, particle, Pi.single_apply]⟩
    Relation.ReflTransGen (fun u v => 0 < rates a 1 u v) x y := by
  intro x y
  exact irreducible ha x y

example {n : ℕ} (q : State n → ℝ) (hn : ∀ x, 0 ≤ q x) (ht : ∑ x, q x = 1)
    (hs : q ᵥ* rates 1 n = 0) : q = fun x => mass 1 n x.val :=
  (unique_stationary zero_lt_one n).2.2.2 q hn ht hs

-- A singular limiting density is allowed. This test uses the atomic expectations explicitly.
example (f : Frequencies →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f x ∂(invariantLaw (show 0 < (1 / 2 : ℝ) by norm_num) n :
      Measure Frequencies)) atTop (𝓝 (∫ x, f x ∂dirichletMeasure (fun _ : Fin 3 => 1 / 2))) :=
  ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp (weakDirichlet (by norm_num)) f
