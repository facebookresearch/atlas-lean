/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Dynamics.LckBogdanovTakens
import Mathlib.Tactic.NormNum

/-!
# Tests for the Bogdanov–Takens bifurcation in wild-type Lck

The explicit bifurcation state is a steady state, while another physical state is not, and a state
with too large a concentration is not physical. The three parts of
`WantedExt.Biology.LckBogdanovTakensWanted.exists_generic_bogdanovTakens` are used together: the
quadratic coefficients are nonzero; unstable periodic solutions coexist with two stable steady
states and a saddle at parameters arbitrarily close to the bifurcation; at distance less than
`1/100` there are parameters with an explicit range of `δ` and `k₃` and a homoclinic orbit whose
points and limit have an explicit range of `x₁`.
-/

open Filter Set
open scoped Topology
open WantedExt.Biology.LckBogdanovTakensWanted

namespace DomainsTest.Biology.Dynamics.LckBogdanovTakens

/-- The bifurcation state is a physical steady state. -/
example : SteadyState bifurcationParameter ![1, 1 / 4] :=
  exists_generic_bogdanovTakens.1.2.2.2.2.1

/-- `fastComplex` is publicly exposed and evaluates cleanly at the bifurcation point. -/
example : 0 < fastComplex bifurcationParameter ![1, 1 / 4] := by
  norm_num [fastComplex, remaining, total, xi, rates, bifurcationParameter]

/-- The physical state `(1/2, 1/2)` is not a steady state at the bifurcation. -/
example : (![1 / 2, 1 / 2] : State) ∈ physical ∧
    vectorField bifurcationParameter ![1 / 2, 1 / 2] ≠ 0 := by
  refine ⟨by norm_num [physical, remaining, total], fun h => ?_⟩
  have h1 := congrFun h 1
  norm_num [vectorField, rates, xi, remaining, total] at h1

/-- Concentrations that exceed the conserved total are not physical. -/
example : (![2, 1 / 4] : State) ∉ physical := by
  norm_num [physical, remaining, total]

/-- The quadratic terms at the bifurcation are nondegenerate. -/
example : quadratic20 bifurcationParameter 1 * quadratic11 bifurcationParameter ≠ 0 := by
  obtain ⟨-, -, -, -, h1, h2, -⟩ := exists_generic_bogdanovTakens.1.2.2.2.2
  exact (mul_pos h1 h2).ne'

/-- Arbitrarily close to the bifurcation, an unstable periodic solution coexists with two stable
steady states and a saddle. -/
theorem exists_cycle_and_bistable {ε : ℝ} (hε : 0 < ε) :
    ∃ p : Parameter, ∃ γ : ℝ → State, Admissible p ∧ dist p bifurcationParameter < ε ∧
      PeriodicSolution p γ ∧ UnstableOrbit p γ ∧ BistableWithSaddle p := by
  obtain ⟨-, h2, r, hr, h3⟩ := exists_generic_bogdanovTakens
  obtain ⟨p, -, γ, -, -, hp, -, -, hp0, hpr, -, -, hγ, hu, hd, -⟩ := h2 (min ε r) (lt_min hε hr)
  exact ⟨p, γ, hp, hpr.trans_le (min_le_left _ _), hγ, hu,
    h3 p hp hp0 (hpr.trans_le (min_le_right _ _))
      ⟨γ, hγ, hu, fun t => (hd t).trans_le (min_le_right _ _)⟩⟩

/-- At distance less than `1/100` from the bifurcation there are three distinct physical steady
states. -/
example : ∃ p : Parameter, dist p bifurcationParameter < 1 / 100 ∧ ∃ a b s : State,
    a ≠ b ∧ a ≠ s ∧ b ≠ s ∧ SteadyState p a ∧ SteadyState p b ∧ SteadyState p s := by
  obtain ⟨p, -, -, hp, -, -, a, b, s, h1, h2, h3, ha, hb, hs, -⟩ :=
    exists_cycle_and_bistable (ε := 1 / 100) (by norm_num)
  exact ⟨p, hp, a, b, s, h1, h2, h3, ha.1, hb.1, hs.1⟩

/-- A homoclinic orbit in an explicit range of parameters and concentrations. -/
example : ∃ q : Parameter, ∃ s : State, ∃ η : ℝ → State, |q 0 - 1 / 6| < 1 / 100 ∧
    |q 1 - 324 / 7| < 1 / 100 ∧ q ≠ bifurcationParameter ∧ (jacobian q s).det < 0 ∧
    Tendsto η atTop (𝓝 s) ∧ Tendsto η atBot (𝓝 s) ∧ (∃ t, η t ≠ s) ∧
    ∀ t, |η t 0 - 1| < 1 / 100 := by
  obtain ⟨-, q, -, η, s, -, -, -, -, -, hq0, hq, -, -, -, hη, -, hd⟩ :=
    exists_generic_bogdanovTakens.2.1 (1 / 100) (by norm_num)
  have h0 := (dist_le_pi_dist q bifurcationParameter 0).trans_lt hq
  have h1 := (dist_le_pi_dist q bifurcationParameter 1).trans_lt hq
  refine ⟨q, s, η, by simpa [Real.dist_eq, bifurcationParameter] using h0,
    by simpa [Real.dist_eq, bifurcationParameter] using h1, dist_pos.1 hq0, hη.1.2,
    hη.2.2.2.2.1, hη.2.2.2.2.2, hη.2.2.2.1, fun t => ?_⟩
  have h2 := (dist_le_pi_dist (η t) bifurcationState 0).trans_lt (hd t)
  simpa [Real.dist_eq, bifurcationState] using h2

end DomainsTest.Biology.Dynamics.LckBogdanovTakens
