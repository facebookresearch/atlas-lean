/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.IntervalMinimizer
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Discrete Pontryagin conditions for regional vaccination in a multi-region SIR model

Regions `j ∈ ι` with populations `N j` carry susceptible, infective and removed counts
`(S, I, R)` at the time steps `i = 0, 1, …`. Under standard incidence the force of infection of
region `j` is `F = ∑ₖ β j k * I k / N j`; `d j` is the common birth and death rate, `γ j` the
recovery rate and `u j` the fraction of susceptibles vaccinated (moved to the removed class) in one
step:

`S' = S - F S + d (N - S) - u S`, `I' = I + F S - (γ + d) I`, `R' = R + γ I - d R + u S`.

If `S + I + R = N j` initially, this holds at every step (`total_trajectory`).

Region `j` minimizes `J(u) = αI I_T - αR R_T + ∑_{i < T} (αI I_i - αR R_i + A / 2 * u_i ^ 2)` over
the sequences with `uMin ≤ u_i ≤ uMax` at the control times `i < T`. As in the source, whose
Hamiltonian carries the costates of region `j` only, the infectives of the other regions enter
region `j`'s problem as a given sequence `e` (`regionalStep`, `cost`). In the multi-region model
the two problems agree when region `j` does not infect the other regions, `β k j = 0` for `k ≠ j`
(`fullCost_eq_cost`).

With the Hamiltonian `H_i`, the running cost `αI I_i - αR R_i + A / 2 * u_i ^ 2` plus
`ζ₁ S_{i+1} + ζ₂ I_{i+1} + ζ₃ R_{i+1}`, the costates run backward from `ζ_T = (0, αI, -αR)` by
`ζ_i = ∂H_i / ∂(S, I, R)` (`costate`, `adjointStep`). The derivative of `J` in the single
control `u_i` is `∂H_i / ∂u_i = A u_i - (ζ₁ - ζ₃) S_i`, with the costates of time `i + 1`
(`hasDerivAt_cost_update`, `hasDerivAt_hamiltonian_control`). For `A > 0` an optimal control is
therefore the projection `min (max uMin ((ζ₁ - ζ₃) S_i / A)) uMax` of the stationary point, and
it minimizes `H_i` over `[uMin, uMax]`.

## Main definitions

* `step`, `trajectory`: the multi-region model with vaccination; `force`: the force of infection.
* `regionalStep`, `regionalTrajectory`: region `j` driven by the other regions' infectives.
* `cost`, `admissible`: the objective functional of region `j` and the admissible controls.
* `hamiltonian`, `adjointStep`, `costate`: the Hamiltonian and the backward costate recursion.
* `fullCost`: the cost of region `j` along the multi-region trajectory.

## Main results

* `total_trajectory`: each region's population is constant.
* `exists_isMinOn_cost`: for `uMin ≤ uMax` an optimal control exists.
* `hasDerivAt_cost_update`: the gradient of the cost is the control derivative of the Hamiltonian.
* `exists_costate_of_isMinOn_cost`: for `A > 0`, an optimal control admits costates with the
  transversality conditions, the costate equations as partial derivatives of the Hamiltonian, the
  minimization of the Hamiltonian over the control interval, and the projection formula
  (`eq_min_max_of_isMinOn_cost`).
* `fullCost_eq_cost`, `exists_isMinOn_fullCost`, `eq_min_max_of_isMinOn_fullCost`: the same in the
  multi-region model when region `j` does not infect the other regions.
* `pontryagin_costFromOne`: with ordered bounds and `A > 0`, an optimum for `costFromOne` exists
  and every optimum satisfies the costate and projection conditions at `1 ≤ i < T`.

## Conventions

`cost` and `fullCost` sum running costs over `i = 0, …, T - 1`; `costFromOne` omits `i = 0`.
The populations `N j` are parameters, so the costate equations do not differentiate `N j`.
The weights and bounds need no sign conditions except `A > 0` for the projection formula
and `uMin ≤ uMax` for existence.

## References

* O. Zakary, M. Rachik and I. Elmouki, "On the analysis of a multi-regions discrete SIR epidemic
  model: an optimal control approach", *International Journal of Dynamics and Control* 5 (2017),
  917–930, Equations (1)–(12), Theorems 3.2.1 and 3.2.2,
  <https://doi.org/10.1007/s40435-016-0233-2> (PMC7133609).
-/

@[expose] public noncomputable section

namespace Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl

open Finset Set

/-- **Compartment sizes of one region.** The susceptible `S`, infective `I` and removed `R`
populations of a region at one time step; the same record holds the three costates
`(ζ₁, ζ₂, ζ₃)` attached to `(S, I, R)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 2, doi:10.1007/s40435-016-0233-2. -/
@[ext]
structure SIR where
  /-- The susceptible compartment (or the costate `ζ₁`). -/
  S : ℝ
  /-- The infective compartment (or the costate `ζ₂`). -/
  I : ℝ
  /-- The removed compartment (or the costate `ζ₃`). -/
  R : ℝ

/-- **Parameters of the multi-region SIR model.** For regions indexed by `ι`: the transmission
coefficients `β j k` between a susceptible of region `j` and an infective of region `k`, the
recovery rates `γ j`, the common birth and death rates `d j`, and the region populations `N j`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 2, Equations (1)–(3), doi:10.1007/s40435-016-0233-2. -/
structure Params (ι : Type*) where
  /-- Transmission coefficients `β j k`. -/
  β : ι → ι → ℝ
  /-- Recovery rates. -/
  γ : ι → ℝ
  /-- Birth and death rates. -/
  d : ι → ℝ
  /-- Region populations. -/
  N : ι → ℝ

variable {ι : Type*} [Fintype ι]

/-- **Standard-incidence force of infection.** In region `j`, with infectives `I k` in the
regions `k`, the force of infection is `∑ₖ β j k * I k / N j`; the incidence is this times the
susceptibles of region `j`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 2 (the incidence before Equation (1)), doi:10.1007/s40435-016-0233-2. -/
def force (P : Params ι) (I : ι → ℝ) (j : ι) : ℝ :=
  ∑ k, P.β j k * I k / P.N j

/-- **One step of the multi-region model with vaccination.** With vaccination fractions `u j`,
every region `j` moves from `x j = (S, I, R)` to
`(S - F S + d (N - S) - u S, I + F S - (γ + d) I, R + γ I - d R + u S)`, where `F` is the force of
infection of region `j`; with `u = 0` these are Equations (1)–(3).

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (1)–(6), doi:10.1007/s40435-016-0233-2. -/
def step (P : Params ι) (u : ι → ℝ) (x : ι → SIR) : ι → SIR := fun j =>
  ⟨(x j).S - force P (fun k => (x k).I) j * (x j).S + P.d j * (P.N j - (x j).S) - u j * (x j).S,
    (x j).I + force P (fun k => (x k).I) j * (x j).S - (P.γ j + P.d j) * (x j).I,
    (x j).R + P.γ j * (x j).I - P.d j * (x j).R + u j * (x j).S⟩

/-- **Trajectory of the multi-region model.** Starting from `x₀`, step `i + 1` applies `step` with
the vaccination fractions `u i` of time `i`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (1)–(6), doi:10.1007/s40435-016-0233-2. -/
def trajectory (P : Params ι) (u : ℕ → ι → ℝ) (x₀ : ι → SIR) : ℕ → ι → SIR
  | 0 => x₀
  | i + 1 => step P (u i) (trajectory P u x₀ i)

/-- **Each region's population is constant.** If `S + I + R = N j` in every region at time `0`,
then `S + I + R = N j` in every region at every time step, whatever the vaccination fractions.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 2 (the computation of `N_{i+1}` after Equation (3)), doi:10.1007/s40435-016-0233-2. -/
theorem total_trajectory (P : Params ι) (u : ℕ → ι → ℝ) {x₀ : ι → SIR}
    (h₀ : ∀ j, (x₀ j).S + (x₀ j).I + (x₀ j).R = P.N j) (i : ℕ) (j : ι) :
    (trajectory P u x₀ i j).S + (trajectory P u x₀ i j).I + (trajectory P u x₀ i j).R =
      P.N j := by
  induction i generalizing j with
  | zero => exact h₀ j
  | succ i ih =>
    have h := ih j
    simp only [trajectory, step]
    linear_combination (1 - P.d j) * h

/-! ## The control problem of one region -/

variable [DecidableEq ι]

/-- **One step of region `j` driven by the other regions.** Region `j` moves from `x = (S, I, R)`
under the vaccination fraction `v`, where the infectives of the other regions `k ≠ j` are the
given values `e k` and region `j`'s own infectives are `x.I` (the value `e j` is not used).

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
def regionalStep (P : Params ι) (j : ι) (e : ι → ℝ) (v : ℝ) (x : SIR) : SIR :=
  ⟨x.S - force P (Function.update e j x.I) j * x.S + P.d j * (P.N j - x.S) - v * x.S,
    x.I + force P (Function.update e j x.I) j * x.S - (P.γ j + P.d j) * x.I,
    x.R + P.γ j * x.I - P.d j * x.R + v * x.S⟩

/-- **Region `j`'s component of the full step.** A step of the multi-region model, read in region
`j`, is the regional step driven by the current infectives of all regions.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
theorem step_apply (P : Params ι) (u : ι → ℝ) (x : ι → SIR) (j : ι) :
    step P u x j = regionalStep P j (fun k => (x k).I) (u j) (x j) := by
  simp [step, regionalStep]

/-- **Own infectives in the force of infection.** With the other regions' infectives `e k` and
region `j`'s own infectives `y`, the force of infection of region `j` is
`β j j * y / N j + ∑_{k ≠ j} β j k * e k / N j`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (10) (only `β_jj` multiplies the infectives of region `j`),
doi:10.1007/s40435-016-0233-2. -/
theorem force_update (P : Params ι) (j : ι) (e : ι → ℝ) (y : ℝ) :
    force P (Function.update e j y) j =
      P.β j j * y / P.N j + ∑ k ∈ univ.erase j, P.β j k * e k / P.N j := by
  rw [force, ← add_sum_erase _ _ (mem_univ j), Function.update_self]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hk)]

/-- **Trajectory of region `j` driven by the other regions.** Starting from `x₀`, step `i + 1`
applies `regionalStep` with the other regions' infectives `e i` and the vaccination fraction
`u i` of time `i`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
def regionalTrajectory (P : Params ι) (j : ι) (e : ℕ → ι → ℝ) (u : ℕ → ℝ) (x₀ : SIR) :
    ℕ → SIR
  | 0 => x₀
  | i + 1 => regionalStep P j (e i) (u i) (regionalTrajectory P j e u x₀ i)

/-- **The full model, read in one region.** Region `j`'s component of the multi-region trajectory
is the regional trajectory driven by the infectives of all regions along the full trajectory,
with region `j`'s own vaccination fractions.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
theorem trajectory_apply_eq_regionalTrajectory (P : Params ι) (u : ℕ → ι → ℝ)
    (x₀ : ι → SIR) (j : ι) (i : ℕ) :
    trajectory P u x₀ i j =
      regionalTrajectory P j (fun i k => (trajectory P u x₀ i k).I) (fun i => u i j) (x₀ j) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [trajectory, step_apply, ih]; rfl

/-- **Weights of the objective functional.** The weight `αI` of the infectives, `αR` of the
removed, and `A` of the vaccination cost.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
structure Weights where
  /-- Weight of the infectives. -/
  αI : ℝ
  /-- Weight of the removed. -/
  αR : ℝ
  /-- Weight of the vaccination cost. -/
  A : ℝ

/-- **Running cost.** At a time step with state `x` and vaccination fraction `v` the cost is
`αI * I - αR * R + A / 2 * v ^ 2`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
def runningCost (W : Weights) (x : SIR) (v : ℝ) : ℝ :=
  W.αI * x.I - W.αR * x.R + W.A / 2 * v ^ 2

/-- **Terminal cost.** At the final time the cost is `αI * I - αR * R`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
def terminalCost (W : Weights) (x : SIR) : ℝ :=
  W.αI * x.I - W.αR * x.R

/-- **Objective functional of region `j`.** Over the horizon `T`, with the other regions'
infectives `e`, the initial state `x₀` and the vaccination fractions `u`, the cost is the terminal
cost at time `T` plus the running costs at the control times `i = 0, …, T - 1`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
def cost (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR) (T : ℕ)
    (u : ℕ → ℝ) : ℝ :=
  terminalCost W (regionalTrajectory P j e u x₀ T) +
    ∑ i ∈ range T, runningCost W (regionalTrajectory P j e u x₀ i) (u i)

/-- **Admissible vaccination sequences.** The sequences with `uMin ≤ u i ≤ uMax` at every control
time `i < T`; later values do not enter the cost.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Section 3.2 (the control set `U_j`), doi:10.1007/s40435-016-0233-2. -/
def admissible (uMin uMax : ℝ) (T : ℕ) : Set (ℕ → ℝ) :=
  {u | ∀ i < T, u i ∈ Icc uMin uMax}

/-- **Hamiltonian of region `j`.** At a time step with state `x`, vaccination fraction `v`,
other regions' infectives `e` and next costates `ζ = (ζ₁, ζ₂, ζ₃)`, the Hamiltonian is the
running cost plus `ζ₁ S' + ζ₂ I' + ζ₃ R'`, where `(S', I', R')` is the regional step.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (8), doi:10.1007/s40435-016-0233-2. -/
def hamiltonian (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ) (x : SIR) (v : ℝ) (ζ : SIR) :
    ℝ :=
  runningCost W x v + ζ.S * (regionalStep P j e v x).S + ζ.I * (regionalStep P j e v x).I +
    ζ.R * (regionalStep P j e v x).R

/-- **One backward step of the costates.** From the next costates `ζ = (ζ₁, ζ₂, ζ₃)`, the state
`x`, the vaccination fraction `v` and the force of infection `F` of region `j`, the costates are
`ζ₁' = (1 - F - d - v) ζ₁ + F ζ₂ + v ζ₃`,
`ζ₂' = αI - β_jj S / N ζ₁ + (1 + β_jj S / N - γ - d) ζ₂ + γ ζ₃` and
`ζ₃' = -αR + (1 - d) ζ₃`: the partial derivatives of the Hamiltonian in `S`, `I` and `R`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (9)–(11), doi:10.1007/s40435-016-0233-2. -/
def adjointStep (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ) (v : ℝ) (x : SIR) (ζ : SIR) :
    SIR :=
  ⟨(1 - force P (Function.update e j x.I) j - P.d j - v) * ζ.S +
      force P (Function.update e j x.I) j * ζ.I + v * ζ.R,
    W.αI - P.β j j * x.S / P.N j * ζ.S + (1 + P.β j j * x.S / P.N j - P.γ j - P.d j) * ζ.I +
      P.γ j * ζ.R,
    -W.αR + (1 - P.d j) * ζ.R⟩

/-- **Terminal costates.** At the final time the costates are `(0, αI, -αR)`, the coefficients of
`S`, `I` and `R` in the terminal cost `αI I - αR R`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2 (transversality conditions), doi:10.1007/s40435-016-0233-2. -/
def terminalCostate (W : Weights) : SIR :=
  ⟨0, W.αI, -W.αR⟩

/-- **Cost to go.** Starting from the state `x` at time `k`, the cost of the next `n` steps under
the vaccination fractions `u`: the running costs at times `k, …, k + n - 1` plus the terminal cost
at time `k + n`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (7), doi:10.1007/s40435-016-0233-2. -/
def costToGo (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (u : ℕ → ℝ) :
    ℕ → ℕ → SIR → ℝ
  | 0, _, x => terminalCost W x
  | n + 1, k, x =>
    runningCost W x (u k) + costToGo P j W e u n (k + 1) (regionalStep P j (e k) (u k) x)

/-- **Costates along a trajectory segment.** Starting from the state `x` at time `k` with `n`
steps left, the costates obtained by running the regional steps forward and `adjointStep`
backward from the terminal costates.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equations (9)–(11), doi:10.1007/s40435-016-0233-2. -/
def costateFrom (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (u : ℕ → ℝ) :
    ℕ → ℕ → SIR → SIR
  | 0, _, _ => terminalCostate W
  | n + 1, k, x =>
    adjointStep P j W (e k) (u k) x
      (costateFrom P j W e u n (k + 1) (regionalStep P j (e k) (u k) x))

/-- **Costates of region `j`.** The costates `ζ i = (ζ₁, ζ₂, ζ₃)` at time `i ≤ T` along the
regional trajectory: `ζ T` is the terminal costate and `ζ i` is `adjointStep` applied to
`ζ (i + 1)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equations (9)–(11), doi:10.1007/s40435-016-0233-2. -/
def costate (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR) (T : ℕ)
    (u : ℕ → ℝ) (i : ℕ) : SIR :=
  costateFrom P j W e u (T - i) i (regionalTrajectory P j e u x₀ i)

/-- **Transversality.** At the final time the costates are `(0, αI, -αR)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2 (transversality conditions), doi:10.1007/s40435-016-0233-2. -/
theorem costate_self (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR) (T : ℕ)
    (u : ℕ → ℝ) : costate P j W e x₀ T u T = ⟨0, W.αI, -W.αR⟩ := by
  simp [costate, costateFrom, terminalCostate]

/-- **Backward recursion of the costates.** For `i < T` the costates at time `i` are obtained by
`adjointStep` from those at time `i + 1`, at the state and vaccination fraction of time `i`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equations (9)–(11), doi:10.1007/s40435-016-0233-2. -/
theorem costate_eq_adjointStep (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} (u : ℕ → ℝ) {i : ℕ} (hi : i < T) :
    costate P j W e x₀ T u i =
      adjointStep P j W (e i) (u i) (regionalTrajectory P j e u x₀ i)
        (costate P j W e x₀ T u (i + 1)) := by
  rw [costate, costate, show T - i = T - (i + 1) + 1 by omega, costateFrom]
  rfl

/-! ## Partial derivatives of the Hamiltonian -/

/-- **The costate equation for `S`.** The partial derivative of the Hamiltonian in the susceptibles
is the first component of `adjointStep`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (9) and proof of Theorem 3.2.2, doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_hamiltonian_S (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ) (x : SIR)
    (v : ℝ) (ζ : SIR) :
    HasDerivAt (fun s => hamiltonian P j W e ⟨s, x.I, x.R⟩ v ζ) (adjointStep P j W e v x ζ).S
      x.S := by
  have h : (fun s => hamiltonian P j W e ⟨s, x.I, x.R⟩ v ζ) = fun s =>
      (W.αI * x.I - W.αR * x.R + W.A / 2 * v ^ 2 + ζ.S * P.d j * P.N j + ζ.I * x.I -
        ζ.I * (P.γ j + P.d j) * x.I + ζ.R * (x.R + P.γ j * x.I - P.d j * x.R)) +
      ((1 - force P (Function.update e j x.I) j - P.d j - v) * ζ.S +
        force P (Function.update e j x.I) j * ζ.I + v * ζ.R) * s := by
    funext s
    simp only [hamiltonian, runningCost, regionalStep]
    ring
  rw [h]
  exact (((hasDerivAt_id' x.S).const_mul _).const_add _).congr_deriv (by simp [adjointStep])

/-- **The costate equation for `I`.** The partial derivative of the Hamiltonian in the infectives
is the second component of `adjointStep`; only `β_jj` multiplies region `j`'s own infectives.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (10) and proof of Theorem 3.2.2, doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_hamiltonian_I (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ) (x : SIR)
    (v : ℝ) (ζ : SIR) :
    HasDerivAt (fun s => hamiltonian P j W e ⟨x.S, s, x.R⟩ v ζ) (adjointStep P j W e v x ζ).I
      x.I := by
  have h : (fun s => hamiltonian P j W e ⟨x.S, s, x.R⟩ v ζ) = fun s =>
      (-(W.αR * x.R) + W.A / 2 * v ^ 2 +
        ζ.S * (x.S - (∑ k ∈ univ.erase j, P.β j k * e k / P.N j) * x.S +
          P.d j * (P.N j - x.S) - v * x.S) +
        ζ.I * (∑ k ∈ univ.erase j, P.β j k * e k / P.N j) * x.S +
        ζ.R * (x.R - P.d j * x.R + v * x.S)) +
      (W.αI - P.β j j * x.S / P.N j * ζ.S + (1 + P.β j j * x.S / P.N j - P.γ j - P.d j) * ζ.I +
        P.γ j * ζ.R) * s := by
    funext s
    simp only [hamiltonian, runningCost, regionalStep, force_update]
    ring
  rw [h]
  exact (((hasDerivAt_id' x.I).const_mul _).const_add _).congr_deriv (by simp [adjointStep])

/-- **The costate equation for `R`.** The partial derivative of the Hamiltonian in the removed is
the third component of `adjointStep`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equation (11) and proof of Theorem 3.2.2, doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_hamiltonian_R (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ) (x : SIR)
    (v : ℝ) (ζ : SIR) :
    HasDerivAt (fun s => hamiltonian P j W e ⟨x.S, x.I, s⟩ v ζ) (adjointStep P j W e v x ζ).R
      x.R := by
  have h : (fun s => hamiltonian P j W e ⟨x.S, x.I, s⟩ v ζ) = fun s =>
      (W.αI * x.I + W.A / 2 * v ^ 2 + ζ.S * (regionalStep P j e v x).S +
        ζ.I * (regionalStep P j e v x).I + ζ.R * (P.γ j * x.I + v * x.S)) +
      (-W.αR + (1 - P.d j) * ζ.R) * s := by
    funext s
    simp only [hamiltonian, runningCost, regionalStep]
    ring
  rw [h]
  exact (((hasDerivAt_id' x.R).const_mul _).const_add _).congr_deriv (by simp [adjointStep])

/-- **Derivative of the Hamiltonian in the control.** The Hamiltonian is a quadratic polynomial in
the vaccination fraction `v`, with derivative `A v - (ζ₁ - ζ₃) S`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
proof of Theorem 3.2.2 (the variation with respect to the control),
doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_hamiltonian_control (P : Params ι) (j : ι) (W : Weights) (e : ι → ℝ)
    (x : SIR) (v : ℝ) (ζ : SIR) :
    HasDerivAt (fun w => hamiltonian P j W e x w ζ) (W.A * v - (ζ.S - ζ.R) * x.S) v := by
  have h : (fun w => hamiltonian P j W e x w ζ) = fun w =>
      hamiltonian P j W e x 0 ζ + (W.A / 2 * w ^ 2 - (ζ.S - ζ.R) * x.S * w) := by
    funext w
    simp only [hamiltonian, runningCost, regionalStep]
    ring
  rw [h]
  refine HasDerivAt.const_add _ ?_
  exact (((hasDerivAt_pow 2 v).const_mul (W.A / 2)).sub ((hasDerivAt_id' v).const_mul
    ((ζ.S - ζ.R) * x.S))).congr_deriv (by norm_num; ring)

/-! ## The gradient of the cost -/

omit [Fintype ι] in
private theorem hasDerivAt_force_update [Fintype ι] (P : Params ι) (j : ι) (e : ι → ℝ)
    {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s => force P (Function.update e j (g s)) j) (P.β j j * g' / P.N j) t := by
  simp only [force_update]
  exact ((hg.const_mul _).div_const _).add_const _

-- The chain rule for the cost to go along a curve of initial states: its derivative is the dot
-- product of the costates with the velocity.
private theorem hasDerivAt_costToGo (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (u : ℕ → ℝ) (n : ℕ) : ∀ (k : ℕ) {c : ℝ → SIR} {δ : SIR} {t : ℝ},
    HasDerivAt (fun s => (c s).S) δ.S t → HasDerivAt (fun s => (c s).I) δ.I t →
    HasDerivAt (fun s => (c s).R) δ.R t →
    HasDerivAt (fun s => costToGo P j W e u n k (c s))
      ((costateFrom P j W e u n k (c t)).S * δ.S + (costateFrom P j W e u n k (c t)).I * δ.I +
        (costateFrom P j W e u n k (c t)).R * δ.R) t := by
  induction n with
  | zero =>
    intro k c δ t _ hI hR
    simp only [costToGo, costateFrom, terminalCost, terminalCostate]
    exact ((hI.const_mul W.αI).sub (hR.const_mul W.αR)).congr_deriv (by ring)
  | succ n ih =>
    intro k c δ t hS hI hR
    have hF := hasDerivAt_force_update P j (e k) hI
    set F := force P (Function.update (e k) j (c t).I) j
    have hS' : HasDerivAt (fun s => (regionalStep P j (e k) (u k) (c s)).S)
        ((1 - F - P.d j - u k) * δ.S - P.β j j * (c t).S / P.N j * δ.I) t :=
      (((hS.sub (hF.mul hS)).add ((hS.const_sub (P.N j)).const_mul (P.d j))).sub
        (hS.const_mul (u k))).congr_deriv (by ring)
    have hI' : HasDerivAt (fun s => (regionalStep P j (e k) (u k) (c s)).I)
        (F * δ.S + (1 + P.β j j * (c t).S / P.N j - P.γ j - P.d j) * δ.I) t :=
      ((hI.add (hF.mul hS)).sub (hI.const_mul (P.γ j + P.d j))).congr_deriv (by ring)
    have hR' : HasDerivAt (fun s => (regionalStep P j (e k) (u k) (c s)).R)
        (u k * δ.S + P.γ j * δ.I + (1 - P.d j) * δ.R) t :=
      (((hR.add (hI.const_mul (P.γ j))).sub (hR.const_mul (P.d j))).add
        (hS.const_mul (u k))).congr_deriv (by ring)
    have h := ih (k + 1) (c := fun s => regionalStep P j (e k) (u k) (c s))
      (δ := ⟨(1 - F - P.d j - u k) * δ.S - P.β j j * (c t).S / P.N j * δ.I,
        F * δ.S + (1 + P.β j j * (c t).S / P.N j - P.γ j - P.d j) * δ.I,
        u k * δ.S + P.γ j * δ.I + (1 - P.d j) * δ.R⟩) hS' hI' hR'
    have hrun : HasDerivAt (fun s => runningCost W (c s) (u k)) (W.αI * δ.I - W.αR * δ.R) t :=
      ((hI.const_mul W.αI).sub (hR.const_mul W.αR)).add_const _
    refine (hrun.add h).congr_deriv ?_
    simp only [costateFrom, adjointStep]
    ring

omit [Fintype ι] [DecidableEq ι] in
private theorem regionalTrajectory_update_of_le (P : Params ι) [Fintype ι] [DecidableEq ι]
    (j : ι) (e : ℕ → ι → ℝ) (u : ℕ → ℝ) (x₀ : SIR) {i m : ℕ} (hm : m ≤ i) (w : ℝ) :
    regionalTrajectory P j e (Function.update u i w) x₀ m = regionalTrajectory P j e u x₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [regionalTrajectory]
    rw [ih (by omega), Function.update_of_ne (by omega)]

private theorem costToGo_update_of_lt (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (u : ℕ → ℝ) {i : ℕ} (w : ℝ) (n : ℕ) :
    ∀ {k : ℕ} (x : SIR), i < k →
      costToGo P j W e (Function.update u i w) n k x = costToGo P j W e u n k x := by
  induction n with
  | zero => intro k x _; rfl
  | succ n ih =>
    intro k x hk
    simp only [costToGo]
    rw [Function.update_of_ne (by omega), ih _ (by omega)]

private theorem costToGo_regionalTrajectory (P : Params ι) (j : ι) (W : Weights)
    (e : ℕ → ι → ℝ) (u : ℕ → ℝ) (x₀ : SIR) (n : ℕ) : ∀ k : ℕ,
    costToGo P j W e u n k (regionalTrajectory P j e u x₀ k) =
      terminalCost W (regionalTrajectory P j e u x₀ (k + n)) +
        ∑ m ∈ range n, runningCost W (regionalTrajectory P j e u x₀ (k + m)) (u (k + m)) := by
  induction n with
  | zero => intro k; simp [costToGo]
  | succ n ih =>
    intro k
    rw [costToGo, show regionalStep P j (e k) (u k) (regionalTrajectory P j e u x₀ k) =
      regionalTrajectory P j e u x₀ (k + 1) from rfl, ih (k + 1), sum_range_succ']
    simp only [add_zero, show k + 1 + n = k + (n + 1) by omega,
      fun m : ℕ => show k + 1 + m = k + (m + 1) by omega]
    ring

private theorem cost_eq_sum_add_costToGo (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} (u : ℕ → ℝ) {i : ℕ} (hi : i ≤ T) :
    cost P j W e x₀ T u = ∑ m ∈ range i, runningCost W (regionalTrajectory P j e u x₀ m) (u m) +
      costToGo P j W e u (T - i) i (regionalTrajectory P j e u x₀ i) := by
  rw [costToGo_regionalTrajectory, cost]
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, sum_range_add]
  ring

/-- **The gradient of the cost is the control derivative of the Hamiltonian.** For `i < T`, as a
function of the vaccination fraction at time `i` alone, the cost of region `j` has derivative
`A u i - (ζ₁ - ζ₃) S` at `u i`, where `S` is the susceptible count at time `i` and
`(ζ₁, ζ₂, ζ₃)` are the costates at time `i + 1`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
proof of Theorem 3.2.2 (the variation with respect to the control),
doi:10.1007/s40435-016-0233-2. -/
theorem hasDerivAt_cost_update (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} (u : ℕ → ℝ) {i : ℕ} (hi : i < T) :
    HasDerivAt (fun w => cost P j W e x₀ T (Function.update u i w))
      (W.A * u i - ((costate P j W e x₀ T u (i + 1)).S - (costate P j W e x₀ T u (i + 1)).R) *
        (regionalTrajectory P j e u x₀ i).S) (u i) := by
  set x := regionalTrajectory P j e u x₀ i
  have hsplit : (fun w => cost P j W e x₀ T (Function.update u i w)) = fun w =>
      (∑ m ∈ range i, runningCost W (regionalTrajectory P j e u x₀ m) (u m)) +
        (runningCost W x w +
          costToGo P j W e u (T - (i + 1)) (i + 1) (regionalStep P j (e i) w x)) := by
    funext w
    rw [cost_eq_sum_add_costToGo P j W e x₀ _ hi.le, show T - i = T - (i + 1) + 1 by omega,
      costToGo, costToGo_update_of_lt P j W e u w _ _ (Nat.lt_succ_self i),
      regionalTrajectory_update_of_le P j e u x₀ le_rfl, Function.update_self]
    congr 1
    refine sum_congr rfl fun m hm => ?_
    rw [regionalTrajectory_update_of_le P j e u x₀ (mem_range.1 hm).le,
      Function.update_of_ne (mem_range.1 hm).ne]
  rw [hsplit]
  refine HasDerivAt.const_add _ ?_
  have hS : HasDerivAt (fun w => (regionalStep P j (e i) w x).S) (-x.S) (u i) :=
    ((hasDerivAt_id (u i)).mul_const x.S |>.const_sub _).congr_deriv (by simp)
  have hI : HasDerivAt (fun w => (regionalStep P j (e i) w x).I) 0 (u i) :=
    hasDerivAt_const _ _
  have hR : HasDerivAt (fun w => (regionalStep P j (e i) w x).R) x.S (u i) :=
    ((hasDerivAt_id (u i)).mul_const x.S |>.const_add _).congr_deriv (by simp)
  have h := hasDerivAt_costToGo P j W e u (T - (i + 1)) (i + 1)
    (c := fun w => regionalStep P j (e i) w x) (δ := ⟨-x.S, 0, x.S⟩) hS hI hR
  have hrun : HasDerivAt (fun w => runningCost W x w) (W.A * u i) (u i) := by
    have := ((hasDerivAt_pow 2 (u i)).const_mul (W.A / 2)).const_add (W.αI * x.I - W.αR * x.R)
    exact this.congr_deriv (by simp; ring)
  have hx1 : regionalStep P j (e i) (u i) x = regionalTrajectory P j e u x₀ (i + 1) := rfl
  rw [hx1] at h
  refine (hrun.add h).congr_deriv ?_
  simp only [costate]
  ring

/-! ## Existence and the necessary conditions -/

/-- **Optimal vaccination is the projected stationary point.** Let `A > 0` and let `u` be an
admissible vaccination sequence that minimizes the cost of region `j` over the admissible
sequences. Then for every control time `i < T`,
`u i = min (max uMin ((ζ₁ - ζ₃) S / A)) uMax`, where `S` is the susceptible count at time `i` and
`(ζ₁, ζ₂, ζ₃)` are the costates at time `i + 1`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equation (12), doi:10.1007/s40435-016-0233-2. -/
theorem eq_min_max_of_isMinOn_cost (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} {uMin uMax : ℝ} {u : ℕ → ℝ} (hA : 0 < W.A)
    (hu : u ∈ admissible uMin uMax T)
    (hmin : IsMinOn (cost P j W e x₀ T) (admissible uMin uMax T) u) {i : ℕ} (hi : i < T) :
    u i = min (max uMin (((costate P j W e x₀ T u (i + 1)).S -
      (costate P j W e x₀ T u (i + 1)).R) * (regionalTrajectory P j e u x₀ i).S / W.A)) uMax := by
  refine MathlibExt.Analysis.Calculus.IntervalMinimizer.eq_min_max_div_of_isMinOn_Icc hA
    (hu i hi) ?_ (hasDerivAt_cost_update P j W e x₀ u hi)
  intro w hw
  have hadm : Function.update u i w ∈ admissible uMin uMax T := by
    intro m hm
    by_cases hmi : m = i
    · subst hmi
      rwa [Function.update_self]
    · rw [Function.update_of_ne hmi]
      exact hu m hm
  have h := hmin hadm
  simp only [Set.mem_ofPred_eq, Function.update_eq_self] at h ⊢
  exact h

omit [Fintype ι] [DecidableEq ι] in
private theorem regionalTrajectory_congr (P : Params ι) [Fintype ι] [DecidableEq ι] (j : ι)
    (e : ℕ → ι → ℝ) {u u' : ℕ → ℝ} (x₀ : SIR) {m : ℕ} (h : ∀ i < m, u i = u' i) :
    regionalTrajectory P j e u x₀ m = regionalTrajectory P j e u' x₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [regionalTrajectory]
    rw [ih fun i hi => h i (by omega), h m (by omega)]

private theorem cost_congr (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR)
    {T : ℕ} {u u' : ℕ → ℝ} (h : ∀ i < T, u i = u' i) :
    cost P j W e x₀ T u = cost P j W e x₀ T u' := by
  rw [cost, cost, regionalTrajectory_congr P j e x₀ h]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [regionalTrajectory_congr P j e x₀ fun m hm => h m (by have := mem_range.1 hi; omega),
    h i (mem_range.1 hi)]

private theorem continuous_regionalTrajectory (P : Params ι) (j : ι) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {X : Type*} [TopologicalSpace X] {f : X → ℕ → ℝ}
    (hf : ∀ i, Continuous fun y => f y i) (m : ℕ) :
    Continuous (fun y => (regionalTrajectory P j e (f y) x₀ m).S) ∧
      Continuous (fun y => (regionalTrajectory P j e (f y) x₀ m).I) ∧
      Continuous (fun y => (regionalTrajectory P j e (f y) x₀ m).R) := by
  induction m with
  | zero =>
    simp only [regionalTrajectory]
    exact ⟨continuous_const, continuous_const, continuous_const⟩
  | succ m ih =>
    obtain ⟨hS, hI, hR⟩ := ih
    simp only [regionalTrajectory, regionalStep, force_update]
    have hm := hf m
    refine ⟨?_, ?_, ?_⟩ <;> fun_prop

/-- **Existence of an optimal vaccination.** If `uMin ≤ uMax`, the cost of region `j` attains
its minimum over the admissible vaccination sequences.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.1, doi:10.1007/s40435-016-0233-2. -/
theorem exists_isMinOn_cost (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR)
    (T : ℕ) {uMin uMax : ℝ} (h : uMin ≤ uMax) :
    ∃ u ∈ admissible uMin uMax T, IsMinOn (cost P j W e x₀ T) (admissible uMin uMax T) u := by
  let ext : (Fin T → ℝ) → ℕ → ℝ := fun v i => if hi : i < T then v ⟨i, hi⟩ else uMin
  have hext : ∀ i, Continuous fun v => ext v i := by
    intro i
    by_cases hi : i < T
    · simpa [ext, hi] using continuous_apply (⟨i, hi⟩ : Fin T)
    · simpa [ext, hi] using continuous_const
  have hcont : Continuous fun v => cost P j W e x₀ T (ext v) := by
    have htraj := continuous_regionalTrajectory P j e x₀ hext
    simp only [cost, terminalCost, runningCost]
    obtain ⟨-, hTI, hTR⟩ := htraj T
    refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun i _ => ?_)
    obtain ⟨-, hiI, hiR⟩ := htraj i
    have he := hext i
    fun_prop
  have hK : IsCompact (Set.univ.pi fun _ : Fin T => Icc uMin uMax) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨v, hvK, hvmin⟩ := hK.exists_isMinOn ⟨fun _ => uMin, fun _ _ => ⟨le_rfl, h⟩⟩
    hcont.continuousOn
  refine ⟨ext v, fun i hi => ?_, fun u hu => ?_⟩
  · simpa [ext, hi] using hvK ⟨i, hi⟩ (Set.mem_univ _)
  · have hmem : (fun i : Fin T => u i) ∈ Set.univ.pi fun _ : Fin T => Icc uMin uMax :=
      fun i _ => hu i i.isLt
    have h1 := hvmin hmem
    have h2 : cost P j W e x₀ T (ext fun i : Fin T => u i) = cost P j W e x₀ T u :=
      cost_congr P j W e x₀ fun i hi => by simp [ext, hi]
    simp only [Set.mem_ofPred_eq] at h1 ⊢
    rwa [h2] at h1

/-- **Discrete Pontryagin conditions for regional vaccination.** Let `A > 0` and let `u` be an
admissible vaccination sequence minimizing the cost of region `j`, the other regions' infectives
entering as the given sequence `e`. Then there are costates `ζ i = (ζ₁, ζ₂, ζ₃)` with
`ζ T = (0, αI, -αR)`, such that for every `i < T`:
* `ζ i` is the partial derivative of the Hamiltonian at time `i` (with costates `ζ (i + 1)`) in
  `S`, `I` and `R`, at the optimal state;
* `u i` minimizes that Hamiltonian over `[uMin, uMax]`;
* `u i = min (max uMin ((ζ₁ - ζ₃) S / A)) uMax` with the costates `ζ (i + 1)`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equations (8)–(12), doi:10.1007/s40435-016-0233-2. -/
theorem exists_costate_of_isMinOn_cost (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} {uMin uMax : ℝ} {u : ℕ → ℝ} (hA : 0 < W.A)
    (hu : u ∈ admissible uMin uMax T)
    (hmin : IsMinOn (cost P j W e x₀ T) (admissible uMin uMax T) u) :
    ∃ ζ : ℕ → SIR, ζ T = ⟨0, W.αI, -W.αR⟩ ∧ ∀ i < T,
      (HasDerivAt (fun s => hamiltonian P j W (e i)
          ⟨s, (regionalTrajectory P j e u x₀ i).I, (regionalTrajectory P j e u x₀ i).R⟩
          (u i) (ζ (i + 1))) (ζ i).S (regionalTrajectory P j e u x₀ i).S ∧
        HasDerivAt (fun s => hamiltonian P j W (e i)
          ⟨(regionalTrajectory P j e u x₀ i).S, s, (regionalTrajectory P j e u x₀ i).R⟩
          (u i) (ζ (i + 1))) (ζ i).I (regionalTrajectory P j e u x₀ i).I ∧
        HasDerivAt (fun s => hamiltonian P j W (e i)
          ⟨(regionalTrajectory P j e u x₀ i).S, (regionalTrajectory P j e u x₀ i).I, s⟩
          (u i) (ζ (i + 1))) (ζ i).R (regionalTrajectory P j e u x₀ i).R) ∧
      IsMinOn (fun v => hamiltonian P j W (e i) (regionalTrajectory P j e u x₀ i) v (ζ (i + 1)))
        (Icc uMin uMax) (u i) ∧
      u i = min (max uMin (((ζ (i + 1)).S - (ζ (i + 1)).R) *
        (regionalTrajectory P j e u x₀ i).S / W.A)) uMax := by
  refine ⟨costate P j W e x₀ T u, costate_self P j W e x₀ T u, fun i hi => ⟨?_, ?_, ?_⟩⟩
  · rw [costate_eq_adjointStep P j W e x₀ u hi]
    exact ⟨hasDerivAt_hamiltonian_S P j W _ _ _ _, hasDerivAt_hamiltonian_I P j W _ _ _ _,
      hasDerivAt_hamiltonian_R P j W _ _ _ _⟩
  · have hu' := eq_min_max_of_isMinOn_cost P j W e x₀ hA hu hmin hi
    have hvi := MathlibExt.Analysis.Calculus.IntervalMinimizer.forall_mul_sub_nonneg_min_max_div
      (c := ((costate P j W e x₀ T u (i + 1)).S - (costate P j W e x₀ T u (i + 1)).R) *
        (regionalTrajectory P j e u x₀ i).S) hA ((hu i hi).1.trans (hu i hi).2)
    rw [← hu'] at hvi
    intro w hw
    have h := hvi w hw
    simp only [Set.mem_ofPred_eq, hamiltonian, runningCost, regionalStep]
    nlinarith [sq_nonneg (w - u i)]
  · exact eq_min_max_of_isMinOn_cost P j W e x₀ hA hu hmin hi

/-! ## Regional vaccination with no running cost at time zero -/

/-- **Regional cost starting at time one.** With the infectives of the other regions fixed at
`e`, charge `αI I_T - αR R_T` at the terminal state and `αI I_i - αR R_i + A u_i² / 2` at
`1 ≤ i < T`. The initial control affects the trajectory but incurs no direct charge.

Source: O. Zakary, M. Rachik and I. Elmouki, *On the analysis of a multi-regions discrete SIR
epidemic model: an optimal control approach*, International Journal of Dynamics and Control 5
(2017), 917–930, Section 3.2, Equation (7) (not read; unverified). -/
def costFromOne (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR) (T : ℕ)
    (u : ℕ → ℝ) : ℝ :=
  terminalCost W (regionalTrajectory P j e u x₀ T) +
    ∑ i ∈ Finset.Ico 1 T, runningCost W (regionalTrajectory P j e u x₀ i) (u i)

private theorem regionalTrajectory_tail (P : Params ι) (j : ι) (e : ℕ → ι → ℝ) (u : ℕ → ℝ)
    (x₀ : SIR) (i : ℕ) :
    regionalTrajectory P j (fun k => e (k + 1)) (fun k => u (k + 1))
      (regionalStep P j (e 0) (u 0) x₀) i = regionalTrajectory P j e u x₀ (i + 1) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [regionalTrajectory, ih]; rfl

private theorem costFromOne_eq_cost_tail (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) (T : ℕ) (u : ℕ → ℝ) :
    costFromOne P j W e x₀ (T + 1) u =
      cost P j W (fun k => e (k + 1)) (regionalStep P j (e 0) (u 0) x₀) T (fun k => u (k + 1)) := by
  simp only [costFromOne, cost, sum_Ico_eq_sum_range, Nat.add_sub_cancel, Nat.add_comm 1,
    regionalTrajectory_tail]

private theorem isMinOn_cost_tail (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ)
    (x₀ : SIR) {T : ℕ} {uMin uMax : ℝ} {u : ℕ → ℝ} (hu : u ∈ admissible uMin uMax (T + 1))
    (hmin : IsMinOn (costFromOne P j W e x₀ (T + 1)) (admissible uMin uMax (T + 1)) u) :
    IsMinOn (cost P j W (fun k => e (k + 1)) (regionalStep P j (e 0) (u 0) x₀) T)
      (admissible uMin uMax T) (fun k => u (k + 1)) := by
  intro v hv
  let w : ℕ → ℝ := fun i => Nat.casesOn i (u 0) v
  have hw : w ∈ admissible uMin uMax (T + 1) := by
    rintro (_ | i) hi
    · exact hu 0 hi
    · exact hv i (Nat.lt_of_succ_lt_succ hi)
  have h := hmin hw
  simp only [Set.mem_ofPred_eq, costFromOne_eq_cost_tail] at h
  exact h

private theorem exists_isMinOn_costFromOne (P : Params ι) (j : ι) (W : Weights)
    (e : ℕ → ι → ℝ) (x₀ : SIR) (T : ℕ) {uMin uMax : ℝ} (h : uMin ≤ uMax) :
    ∃ u ∈ admissible uMin uMax T,
      IsMinOn (costFromOne P j W e x₀ T) (admissible uMin uMax T) u := by
  have hcont : Continuous (costFromOne P j W e x₀ T) := by
    have htraj := continuous_regionalTrajectory P j e x₀ (f := id) (fun i => continuous_apply i)
    simp only [id_eq] at htraj
    unfold costFromOne terminalCost runningCost
    obtain ⟨-, hI, hR⟩ := htraj T
    refine Continuous.add (by fun_prop) (continuous_finsetSum _ fun i _ => ?_)
    obtain ⟨-, hiI, hiR⟩ := htraj i
    fun_prop
  have hK : IsCompact (Set.univ.pi fun _ : ℕ => Icc uMin uMax) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  obtain ⟨u, hu, hmin⟩ := hK.exists_isMinOn ⟨fun _ => uMin, fun _ _ => ⟨le_rfl, h⟩⟩
    hcont.continuousOn
  refine ⟨u, fun i _ => hu i (Set.mem_univ _), fun v hv => ?_⟩
  -- Values past the horizon are unrestricted and do not enter the objective.
  let w := fun i => if i < T then v i else uMin
  have hw : w ∈ Set.univ.pi fun _ : ℕ => Icc uMin uMax := by
    intro i _
    unfold w
    split
    · exact hv i ‹i < T›
    · exact ⟨le_rfl, h⟩
  have heq (i : ℕ) (hi : i ≤ T) :
      regionalTrajectory P j e w x₀ i = regionalTrajectory P j e v x₀ i :=
    regionalTrajectory_congr P j e x₀ fun k hk => ite_eq_left (hk.trans_le hi)
  have heq' : costFromOne P j W e x₀ T w = costFromOne P j W e x₀ T v := by
    unfold costFromOne
    rw [heq T le_rfl]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hiT := (Finset.mem_Ico.mp hi).2
    rw [heq i hiT.le, show w i = v i from ite_eq_left hiT]
  simpa only [Set.mem_ofPred_eq, heq'] using hmin hw

/-- **Discrete Pontryagin conditions with an uncharged initial control.** For fixed infectives
`e` in the other regions, ordered control bounds and `A > 0`, a minimizer of `costFromOne`
exists. Every minimizer has terminal costate `(0, αI, -αR)` and, at `1 ≤ i < T`, costates equal
to the three state partials of the Hamiltonian and control equal to the projection of
`(ζ₁(i+1) - ζ₃(i+1)) S_i / A` onto the control interval. No projection is asserted at time zero.
The other signs of the model parameters and weights and the restriction of the bounds to `(0,1)`
are not needed for these conclusions.

Source: O. Zakary, M. Rachik and I. Elmouki, *On the analysis of a multi-regions discrete SIR
epidemic model: an optimal control approach*, International Journal of Dynamics and Control 5
(2017), 917–930, §3.2, Eqs. (7)–(12), Theorems 3.2.1 and 3.2.2 (not read; unverified).
The restriction of the projection to `1 ≤ i < T` is derived here. -/
theorem pontryagin_costFromOne (P : Params ι) (j : ι) (W : Weights) (e : ℕ → ι → ℝ) (x₀ : SIR)
    (T : ℕ) {uMin uMax : ℝ} (h : uMin ≤ uMax) (hA : 0 < W.A) :
    let U := admissible uMin uMax T
    let J := costFromOne P j W e x₀ T
    (∃ u ∈ U, IsMinOn J U u) ∧
    ∀ u ∈ U, IsMinOn J U u → ∃ ζ : ℕ → SIR, ζ T = ⟨0, W.αI, -W.αR⟩ ∧ ∀ i, 1 ≤ i → i < T →
      let x := regionalTrajectory P j e u x₀ i
      let H := fun y => hamiltonian P j W (e i) y (u i) (ζ (i + 1))
      HasDerivAt (fun s => H ⟨s, x.I, x.R⟩) (ζ i).S x.S ∧
      HasDerivAt (fun z => H ⟨x.S, z, x.R⟩) (ζ i).I x.I ∧
      HasDerivAt (fun r => H ⟨x.S, x.I, r⟩) (ζ i).R x.R ∧
      u i = min (max uMin (((ζ (i + 1)).S - (ζ (i + 1)).R) * x.S / W.A)) uMax := by
  refine ⟨exists_isMinOn_costFromOne P j W e x₀ T h, ?_⟩
  intro u hu hmin
  cases T with
  | zero => exact ⟨fun _ => terminalCostate W, rfl, fun i _ hi => (Nat.not_lt_zero i hi).elim⟩
  | succ n =>
    have ht := isMinOn_cost_tail P j W e x₀ hu hmin
    obtain ⟨z, hz, hstep⟩ := exists_costate_of_isMinOn_cost P j W _ _ hA
      (fun i hi => hu (i + 1) (Nat.succ_lt_succ hi)) ht
    refine ⟨fun i => z (i - 1), hz, ?_⟩
    rintro (_ | i) hi hiT
    · omega
    have hs := hstep i (Nat.lt_of_succ_lt_succ hiT)
    rw [regionalTrajectory_tail] at hs
    exact ⟨hs.1.1, hs.1.2.1, hs.1.2.2, hs.2.2⟩

/-! ## The multi-region model when region `j` does not infect the other regions -/

/-- **Cost of region `j` in the multi-region model.** With the vaccination fractions `U` of all
regions, replaced in region `j` by `v`, the cost of region `j` (terminal cost at time `T` plus the
running costs at the control times `i < T`) along the multi-region trajectory.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(7), doi:10.1007/s40435-016-0233-2. -/
def fullCost (P : Params ι) (j : ι) (W : Weights) (U : ℕ → ι → ℝ) (x₀ : ι → SIR) (T : ℕ)
    (v : ℕ → ℝ) : ℝ :=
  terminalCost W (trajectory P (fun i => Function.update (U i) j (v i)) x₀ T j) +
    ∑ i ∈ range T,
      runningCost W (trajectory P (fun i => Function.update (U i) j (v i)) x₀ i j) (v i)

/-- **The other regions do not see region `j`'s vaccination.** If `β k j = 0` for every
`k ≠ j`, replacing region `j`'s vaccination fractions by `v` leaves the trajectory of every other
region unchanged.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(6), doi:10.1007/s40435-016-0233-2. -/
theorem trajectory_update_of_ne (P : Params ι) {j : ι} (hexp : ∀ k ≠ j, P.β k j = 0)
    (U : ℕ → ι → ℝ) (x₀ : ι → SIR) (v : ℕ → ℝ) (i : ℕ) : ∀ k ≠ j,
    trajectory P (fun i => Function.update (U i) j (v i)) x₀ i k = trajectory P U x₀ i k := by
  induction i with
  | zero => intro k _; rfl
  | succ i ih =>
    intro k hk
    have hF : force P (fun m => (trajectory P (fun i => Function.update (U i) j (v i)) x₀ i m).I)
        k = force P (fun m => (trajectory P U x₀ i m).I) k := by
      refine sum_congr rfl fun m _ => ?_
      by_cases hm : m = j
      · subst hm
        simp [hexp k hk]
      · simp only [ih m hm]
    simp only [trajectory, step]
    rw [hF, ih k hk, Function.update_of_ne hk]

omit [Fintype ι] in
private theorem regionalTrajectory_congr_input [Fintype ι] (P : Params ι) (j : ι)
    {e e' : ℕ → ι → ℝ} (h : ∀ i, ∀ k ≠ j, e i k = e' i k) (u : ℕ → ℝ) (x₀ : SIR) (m : ℕ) :
    regionalTrajectory P j e u x₀ m = regionalTrajectory P j e' u x₀ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hupd : ∀ y, Function.update (e m) j y = Function.update (e' m) j y := fun y => by
      funext k
      by_cases hk : k = j
      · subst hk
        simp
      · simp [Function.update_of_ne hk, h m k hk]
    simp only [regionalTrajectory, regionalStep, ih, hupd]

/-- **Region `j`'s cost when it does not infect the other regions.** If `β k j = 0` for every
`k ≠ j`, the other regions' trajectories do not depend on region `j`'s vaccination, and the cost
of region `j` in the multi-region model is its regional cost driven by the other regions'
infectives along the multi-region trajectory under `U`.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Equations (4)–(8) (the Hamiltonian of region `j` carries costates of region `j` only),
doi:10.1007/s40435-016-0233-2. -/
theorem fullCost_eq_cost (P : Params ι) {j : ι} (hexp : ∀ k ≠ j, P.β k j = 0) (W : Weights)
    (U : ℕ → ι → ℝ) (x₀ : ι → SIR) (T : ℕ) (v : ℕ → ℝ) :
    fullCost P j W U x₀ T v = cost P j W (fun i k => (trajectory P U x₀ i k).I) (x₀ j) T v := by
  have htraj : ∀ i, trajectory P (fun i => Function.update (U i) j (v i)) x₀ i j =
      regionalTrajectory P j (fun i k => (trajectory P U x₀ i k).I) v (x₀ j) i := fun i => by
    rw [trajectory_apply_eq_regionalTrajectory]
    simp only [Function.update_self]
    exact regionalTrajectory_congr_input P j (fun i k hk => by
      rw [trajectory_update_of_ne P hexp U x₀ v i k hk]) v (x₀ j) i
  simp only [fullCost, cost, htraj]

/-- **Discrete Pontryagin conditions in the multi-region model.** Suppose region `j` does not
infect the other regions (`β k j = 0` for `k ≠ j`), `A > 0`, and the vaccination sequence `v` of
region `j` is admissible and minimizes region `j`'s cost in the multi-region model, the other
regions' vaccination fractions `U` being fixed. Then for every control time `i < T`,
`v i = min (max uMin ((ζ₁ - ζ₃) S / A)) uMax`, where `S` is region `j`'s susceptible count at
time `i` and `(ζ₁, ζ₂, ζ₃)` are the costates at time `i + 1` of region `j` driven by the other
regions' infectives.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.2, Equation (12), doi:10.1007/s40435-016-0233-2. -/
theorem eq_min_max_of_isMinOn_fullCost (P : Params ι) {j : ι} (hexp : ∀ k ≠ j, P.β k j = 0)
    (W : Weights) (U : ℕ → ι → ℝ) (x₀ : ι → SIR) {T : ℕ} {uMin uMax : ℝ} {v : ℕ → ℝ}
    (hA : 0 < W.A) (hv : v ∈ admissible uMin uMax T)
    (hmin : IsMinOn (fullCost P j W U x₀ T) (admissible uMin uMax T) v) {i : ℕ} (hi : i < T) :
    v i = min (max uMin
      (((costate P j W (fun i k => (trajectory P U x₀ i k).I) (x₀ j) T v (i + 1)).S -
        (costate P j W (fun i k => (trajectory P U x₀ i k).I) (x₀ j) T v (i + 1)).R) *
          (trajectory P (fun i => Function.update (U i) j (v i)) x₀ i j).S / W.A)) uMax := by
  have hcost : fullCost P j W U x₀ T =
      cost P j W (fun i k => (trajectory P U x₀ i k).I) (x₀ j) T :=
    funext (fullCost_eq_cost P hexp W U x₀ T)
  rw [hcost] at hmin
  rw [trajectory_apply_eq_regionalTrajectory]
  simp only [Function.update_self]
  rw [regionalTrajectory_congr_input P j (e' := fun i k => (trajectory P U x₀ i k).I)
    (fun i k hk => by rw [trajectory_update_of_ne P hexp U x₀ v i k hk]) v (x₀ j) i]
  exact eq_min_max_of_isMinOn_cost P j W _ (x₀ j) hA hv hmin hi

/-- **Existence of an optimal vaccination in the multi-region model.** If region `j` does not
infect the other regions and `uMin ≤ uMax`, region `j`'s cost in the multi-region model attains
its minimum over the admissible vaccination sequences.

Source: O. Zakary, M. Rachik and I. Elmouki, Int. J. Dyn. Control 5 (2017), 917–930,
Theorem 3.2.1, doi:10.1007/s40435-016-0233-2. -/
theorem exists_isMinOn_fullCost (P : Params ι) {j : ι} (hexp : ∀ k ≠ j, P.β k j = 0)
    (W : Weights) (U : ℕ → ι → ℝ) (x₀ : ι → SIR) (T : ℕ) {uMin uMax : ℝ} (h : uMin ≤ uMax) :
    ∃ v ∈ admissible uMin uMax T, IsMinOn (fullCost P j W U x₀ T) (admissible uMin uMax T) v := by
  rw [funext (fullCost_eq_cost P hexp W U x₀ T)]
  exact exists_isMinOn_cost P j W _ (x₀ j) T h

end Domains.Biology.Epidemiology.MultiRegionDiscreteSIRControl
