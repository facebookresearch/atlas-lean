/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl

@[expose] public section

/-!
# Tests for discrete Pontryagin conditions in the multi-region SIR model

Two regions with distinct transmission coefficients `β = ((1/2, 1/4), (1/5, 1/3))`, recovery rates
`(1/10, 1/5)`, birth and death rates `(1/20, 1/25)` and populations `(10, 8)`, started at
`(6, 2, 2)` and `(5, 1, 2)`. The weights are `αI = 3`, `αR = 1/2` and `A = 4`. For region `0` the
other region's infectives are `e i = (100, i + 1)` (the value `100` stands in region `0`'s own slot,
which the regional step ignores) and the vaccination fractions are `u i = (i + 1) / 10`.

The examples evaluate every definition at these data exactly: the force of infection, one step of
the multi-region model in both regions, a two-step trajectory with time-varying controls, the
regional step and trajectory, the running, terminal and total costs over two steps, membership in
the admissible set at its boundary and at the horizon, the Hamiltonian, one backward costate step,
the cost to go over one and two steps, the costates over a horizon of two steps, and the cost of
region `0` in the multi-region model, which depends on region `1`'s infectives after one step. The
derivative of the cost in the first control is `-1591/200`; a second parameter set with
`β 1 0 = 0` exercises the multi-region results, and an existence-plus-necessity example shows that
the projection formula applies to an optimal control.
-/

set_option autoImplicit false

open Finset Set

namespace DomainsTest.Biology.Epidemiology.MultiRegionDiscreteSIRControl

open Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl

/-- **Two-region test parameters.** Transmission `β = ((1/2, 1/4), (1/5, 1/3))`, recovery
`(1/10, 1/5)`, birth and death `(1/20, 1/25)` and populations `(10, 8)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (1)–(3), doi:10.1007/s40435-016-0233-2. -/
noncomputable def P₀ : Params (Fin 2) :=
  ⟨![![1 / 2, 1 / 4], ![1 / 5, 1 / 3]], ![1 / 10, 1 / 5], ![1 / 20, 1 / 25], ![10, 8]⟩

/-- **Test parameters without transmission from region `0` to region `1`.** As `P₀`, but with
`β 1 0 = 0`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (1)–(3), doi:10.1007/s40435-016-0233-2. -/
noncomputable def P₁ : Params (Fin 2) :=
  ⟨![![1 / 2, 1 / 4], ![0, 1 / 3]], ![1 / 10, 1 / 5], ![1 / 20, 1 / 25], ![10, 8]⟩

/-- **Initial test state.** Region `0` starts at `(6, 2, 2)` and region `1` at `(5, 1, 2)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 2, doi:10.1007/s40435-016-0233-2. -/
def x₀ : Fin 2 → SIR :=
  ![⟨6, 2, 2⟩, ⟨5, 1, 2⟩]

/-- **Test weights.** `αI = 3`, `αR = 1/2` and `A = 4`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
noncomputable def W₀ : Weights :=
  ⟨3, 1 / 2, 4⟩

/-- **Test input of the other regions.** At time `i` the infectives are `(100, i + 1)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
def e₀ : ℕ → Fin 2 → ℝ :=
  fun i => ![100, (i : ℝ) + 1]

/-- **Test vaccination fractions.** At time `i` the fraction is `(i + 1) / 10`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 3.1, doi:10.1007/s40435-016-0233-2. -/
noncomputable def u₀ : ℕ → ℝ :=
  fun i => ((i : ℝ) + 1) / 10

/-! ## The model -/

example : force P₀ ![2, 1] 0 = 1 / 8 := by
  norm_num [force, P₀, Fin.sum_univ_two]

example : force P₀ ![2, 1] 1 = 11 / 120 := by
  norm_num [force, P₀, Fin.sum_univ_two]

example : step P₀ ![1 / 10, 1 / 5] x₀ 0 = ⟨97 / 20, 49 / 20, 27 / 10⟩ := by
  norm_num [step, force, P₀, x₀, Fin.sum_univ_two]

example : step P₀ ![1 / 10, 1 / 5] x₀ 1 = ⟨2197 / 600, 731 / 600, 78 / 25⟩ := by
  norm_num [step, force, P₀, x₀, Fin.sum_univ_two]

example : trajectory P₀ (fun i => ![u₀ i, 1 / 5]) x₀ 0 = x₀ := rfl

example : trajectory P₀ (fun i => ![u₀ i, 1 / 5]) x₀ 2 0 =
    ⟨1629913 / 480000, 1355687 / 480000, 189 / 50⟩ := by
  norm_num [trajectory, step, force, P₀, x₀, u₀, Fin.sum_univ_two]

/-- The populations `10` and `8` are conserved under any vaccination. -/
example (u : ℕ → Fin 2 → ℝ) (i : ℕ) :
    (trajectory P₀ u x₀ i 1).S + (trajectory P₀ u x₀ i 1).I + (trajectory P₀ u x₀ i 1).R = 8 :=
  total_trajectory P₀ u (fun j => by fin_cases j <;> norm_num [x₀, P₀]) i 1

example : regionalStep P₀ 0 ![100, 1] (1 / 10) ⟨6, 2, 2⟩ = ⟨97 / 20, 49 / 20, 27 / 10⟩ := by
  norm_num [regionalStep, force, P₀, Fin.sum_univ_two]

example : regionalStep P₀ 1 ![2, 100] (1 / 5) ⟨5, 1, 2⟩ = ⟨2197 / 600, 731 / 600, 78 / 25⟩ := by
  norm_num [regionalStep, force, P₀, Fin.sum_univ_two]

example : regionalTrajectory P₀ 0 e₀ u₀ (x₀ 0) 2 = ⟨26407 / 8000, 23353 / 8000, 189 / 50⟩ := by
  norm_num [regionalTrajectory, regionalStep, force, P₀, x₀, e₀, u₀, Fin.sum_univ_two]

/-! ## The control problem -/

example : runningCost W₀ ⟨6, 2, 2⟩ (1 / 10) = 251 / 50 := by
  norm_num [runningCost, W₀]

example : terminalCost W₀ ⟨6, 2, 2⟩ = 5 := by
  norm_num [terminalCost, W₀]

example : cost P₀ 0 W₀ e₀ (x₀ 0) 2 u₀ = 143739 / 8000 := by
  norm_num [cost, regionalTrajectory, regionalStep, force, runningCost, terminalCost, P₀, x₀,
    e₀, u₀, W₀, Fin.sum_univ_two, Finset.sum_range_succ]

/-- The controls `1/10` and `1/5` at times `0` and `1` sit on the bounds; time `2` is past the
horizon. -/
example : u₀ ∈ admissible (1 / 10) (1 / 5) 2 := by
  intro i hi
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> norm_num [u₀]

example : u₀ ∉ admissible (1 / 10) (1 / 5) 3 := fun h => by
  have := (h 2 (by norm_num)).2
  norm_num [u₀] at this

example : u₀ ∉ admissible (1 / 5) (1 / 2) 1 := fun h => by
  have := (h 0 (by norm_num)).1
  norm_num [u₀] at this

example : hamiltonian P₀ 0 W₀ ![100, 1] ⟨6, 2, 2⟩ (1 / 10) ⟨2, -1, 3⟩ = 2037 / 100 := by
  norm_num [hamiltonian, runningCost, regionalStep, force, P₀, W₀, Fin.sum_univ_two]

/-- The Hamiltonian at a vaccination fraction different from `γ 0` and a state with `I ≠ R`. -/
example : hamiltonian P₀ 0 W₀ ![100, 1] ⟨6, 2, 3⟩ (3 / 10) ⟨2, -1, 3⟩ = 602 / 25 := by
  norm_num [hamiltonian, runningCost, regionalStep, force, P₀, W₀, Fin.sum_univ_two]

example : adjointStep P₀ 0 W₀ ![100, 1] (1 / 10) ⟨6, 2, 2⟩ ⟨2, -1, 3⟩ =
    ⟨13 / 8, 31 / 20, 47 / 20⟩ := by
  norm_num [adjointStep, force, P₀, W₀, Fin.sum_univ_two]

example : terminalCostate W₀ = ⟨0, 3, -1 / 2⟩ := by
  norm_num [terminalCostate, W₀]

example : costToGo P₀ 0 W₀ e₀ u₀ 1 1 ⟨6, 2, 2⟩ = 1123 / 100 := by
  norm_num [costToGo, regionalStep, force, runningCost, terminalCost, P₀, e₀, u₀, W₀,
    Fin.sum_univ_two]

/-- Over two steps from time `0` the cost to go is the cost `143739/8000` of the horizon `2`. -/
example : costToGo P₀ 0 W₀ e₀ u₀ 2 0 ⟨6, 2, 2⟩ = 143739 / 8000 := by
  norm_num [costToGo, regionalStep, force, runningCost, terminalCost, P₀, e₀, u₀, W₀,
    Fin.sum_univ_two]

example : costateFrom P₀ 0 W₀ e₀ u₀ 1 1 ⟨6, 2, 2⟩ = ⟨7 / 20, 32 / 5, -39 / 40⟩ := by
  norm_num [costateFrom, adjointStep, terminalCostate, force, P₀, e₀, u₀, W₀, Fin.sum_univ_two]

example : costate P₀ 0 W₀ e₀ (x₀ 0) 2 u₀ 0 = ⟨7869 / 8000, 79511 / 8000, -1141 / 800⟩ := by
  norm_num [costate, costateFrom, adjointStep, terminalCostate, regionalTrajectory, regionalStep,
    force, P₀, x₀, e₀, u₀, W₀, Fin.sum_univ_two]

example : costate P₀ 0 W₀ e₀ (x₀ 0) 2 u₀ 1 = ⟨167 / 400, 2491 / 400, -39 / 40⟩ := by
  norm_num [costate, costateFrom, adjointStep, terminalCostate, regionalTrajectory, regionalStep,
    force, P₀, x₀, e₀, u₀, W₀, Fin.sum_univ_two]

example : costate P₀ 0 W₀ e₀ (x₀ 0) 2 u₀ 2 = ⟨0, 3, -1 / 2⟩ := by
  rw [costate_self]
  norm_num [W₀]

example : fullCost P₀ 0 W₀ (fun _ => ![7, 1 / 5]) x₀ 2 u₀ = 2829287 / 160000 := by
  norm_num [fullCost, trajectory, step, force, runningCost, terminalCost, P₀, x₀, u₀, W₀,
    Fin.sum_univ_two, Finset.sum_range_succ]

/-! ## The necessary conditions -/

/-- The derivative of the cost in the first control is `A u 0 - (ζ₁ - ζ₃) S 0 = -1591/200`, with
the costates `(167/400, 2491/400, -39/40)` at time `1`. -/
example : HasDerivAt (fun w => cost P₀ 0 W₀ e₀ (x₀ 0) 2 (Function.update u₀ 0 w)) (-1591 / 200)
    (1 / 10) := by
  have h := hasDerivAt_cost_update P₀ 0 W₀ e₀ (x₀ 0) u₀ (T := 2) (i := 0) (by norm_num)
  have hc : costate P₀ 0 W₀ e₀ (x₀ 0) 2 u₀ 1 = ⟨167 / 400, 2491 / 400, -39 / 40⟩ := by
    norm_num [costate, costateFrom, adjointStep, terminalCostate, regionalTrajectory,
      regionalStep, force, P₀, x₀, e₀, u₀, W₀, Fin.sum_univ_two]
  have hu : u₀ 0 = 1 / 10 := by norm_num [u₀]
  rw [hc, hu] at h
  refine h.congr_deriv ?_
  norm_num [W₀, x₀, regionalTrajectory]

/-- An optimal vaccination with bounds `1/10` and `1/2` exists over two steps, and it is the
projected stationary point at both control times. -/
example : ∃ u ∈ admissible (1 / 10) (1 / 2) 2, ∀ i < 2,
    u i = min (max (1 / 10) (((costate P₀ 0 W₀ e₀ (x₀ 0) 2 u (i + 1)).S -
      (costate P₀ 0 W₀ e₀ (x₀ 0) 2 u (i + 1)).R) * (regionalTrajectory P₀ 0 e₀ u (x₀ 0) i).S /
        W₀.A)) (1 / 2) := by
  obtain ⟨u, hu, hmin⟩ :=
    exists_isMinOn_cost P₀ 0 W₀ e₀ (x₀ 0) 2 (by norm_num : (1 : ℝ) / 10 ≤ 1 / 2)
  exact ⟨u, hu, fun i hi => eq_min_max_of_isMinOn_cost P₀ 0 W₀ e₀ (x₀ 0) (by norm_num [W₀]) hu
    hmin hi⟩

/-- With `β 1 0 = 0`, region `1`'s trajectory does not see region `0`'s vaccination. -/
example (U : ℕ → Fin 2 → ℝ) (v : ℕ → ℝ) (i : ℕ) :
    trajectory P₁ (fun i => Function.update (U i) 0 (v i)) x₀ i 1 = trajectory P₁ U x₀ i 1 :=
  trajectory_update_of_ne P₁ (fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    · simp [P₁]) U x₀ v i 1
    (by decide)

/-- With `β 1 0 = 1/5 ≠ 0`, region `1`'s infectives after three steps depend on region `0`'s
vaccination: the fractions `1/10` and `0` give different values. -/
example : (trajectory P₀ (fun _ => ![1 / 10, 1 / 5]) x₀ 3 1).I ≠
    (trajectory P₀ (fun _ => ![0, 1 / 5]) x₀ 3 1).I := by
  norm_num [trajectory, step, force, P₀, x₀, Fin.sum_univ_two]

/-- An optimal vaccination of region `0` in the multi-region model with `β 1 0 = 0` exists and
is the projected stationary point. -/
example (U : ℕ → Fin 2 → ℝ) : ∃ v ∈ admissible (1 / 10) (1 / 2) 2, ∀ i < 2,
    v i = min (max (1 / 10)
      (((costate P₁ 0 W₀ (fun i k => (trajectory P₁ U x₀ i k).I) (x₀ 0) 2 v (i + 1)).S -
        (costate P₁ 0 W₀ (fun i k => (trajectory P₁ U x₀ i k).I) (x₀ 0) 2 v (i + 1)).R) *
          (trajectory P₁ (fun i => Function.update (U i) 0 (v i)) x₀ i 0).S / W₀.A)) (1 / 2) := by
  have hexp : ∀ k ≠ (0 : Fin 2), P₁.β k 0 = 0 := fun k hk => by
    fin_cases k
    · exact absurd rfl hk
    · simp [P₁]
  obtain ⟨v, hv, hmin⟩ := exists_isMinOn_fullCost P₁ hexp W₀ U x₀ 2
    (by norm_num : (1 : ℝ) / 10 ≤ 1 / 2)
  exact ⟨v, hv, fun i hi => eq_min_max_of_isMinOn_fullCost P₁ hexp W₀ U x₀ (by norm_num [W₀]) hv
    hmin hi⟩

/-- For one susceptible, no transmission and weights `(1,1,2)`, the one-step objectives
`-u₀` and `u₀² - u₀` have distinct optimal first controls on `[1/4,3/4]`. -/
example :
    let P : Params Unit := ⟨0, 0, 0, fun _ => 1⟩
    let W : Weights := ⟨1, 1, 2⟩
    let x : SIR := ⟨1, 0, 0⟩
    let U := admissible (1 / 4) (3 / 4) 1
    ∀ u ∈ U, (IsMinOn (costFromOne P () W 0 x 1) U u ↔ u 0 = 3 / 4) ∧
      (IsMinOn (cost P () W 0 x 1) U u ↔ u 0 = 1 / 2) := by
  intro P W x U u hu
  have hmax : (fun _ => (3 : ℝ) / 4) ∈ U := fun _ _ => by norm_num
  have hmid : (fun _ => (1 : ℝ) / 2) ∈ U := fun _ _ => by norm_num
  have h₁ (v : ℕ → ℝ) : costFromOne P () W 0 x 1 v = -v 0 := by
    norm_num [costFromOne, terminalCost, regionalTrajectory, regionalStep, force, P, W, x]
  have h₂ (v : ℕ → ℝ) : cost P () W 0 x 1 v = v 0 ^ 2 - v 0 := by
    norm_num [cost, terminalCost, runningCost, regionalTrajectory, regionalStep, force, P, W, x]
    ring
  refine ⟨⟨fun h => ?_, fun h v hv => ?_⟩, ⟨fun h => ?_, fun h v _ => ?_⟩⟩
  · have he := h hmax
    simp only [Set.mem_ofPred_eq, h₁, neg_le_neg_iff] at he
    exact le_antisymm (hu 0 (by decide)).2 he
  · simp only [Set.mem_ofPred_eq, h₁, h, neg_le_neg_iff]
    exact (hv 0 (by decide)).2
  · have he := h hmid
    simp only [Set.mem_ofPred_eq, h₂] at he
    nlinarith
  · simp only [Set.mem_ofPred_eq, h₂, h]
    nlinarith [sq_nonneg (v 0 - 1 / 2)]

/-- The last control of a two-step minimizer uses the susceptible count at time one and
terminal costate difference `αR = 1/2`, with control weight `4`. -/
example : ∃ u ∈ admissible (1 / 10) (1 / 2) 2,
    IsMinOn (costFromOne P₀ 0 W₀ e₀ (x₀ 0) 2) (admissible (1 / 10) (1 / 2) 2) u ∧
    u 1 = min (max (1 / 10) ((1 / 2) * (regionalTrajectory P₀ 0 e₀ u (x₀ 0) 1).S / 4))
      (1 / 2) := by
  obtain ⟨⟨u, hu, hmin⟩, h⟩ := pontryagin_costFromOne P₀ 0 W₀ e₀ (x₀ 0) 2
    (by norm_num : (1 : ℝ) / 10 ≤ 1 / 2) (by norm_num [W₀])
  obtain ⟨ζ, hζ, hstep⟩ := h u hu hmin
  refine ⟨u, hu, hmin, ?_⟩
  simpa [hζ, W₀] using (hstep 1 le_rfl (by decide)).2.2.2

end DomainsTest.Biology.Epidemiology.MultiRegionDiscreteSIRControl
