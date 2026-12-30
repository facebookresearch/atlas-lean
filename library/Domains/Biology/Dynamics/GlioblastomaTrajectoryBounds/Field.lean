/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Dynamics.GlioblastomaImmune
public import Domains.Biology.Ecology.ConsumerResourceInvasion
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Trajectories and coordinate bounds in the glioblastoma–immune model

## References

* [H. G. Anderson et al., *Global stability and parameter analysis reinforce therapeutic
  targets of PD-L1-PD-1 and MDSCs for glioblastoma* (§3, Theorem 5)
  (not read; unverified)][anderson2024glioblastoma].
-/

@[expose] public noncomputable section

namespace Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound

open Set
open scoped Manifold

/-- The state lists the glioma, activated T-cell and suppressor-cell counts, in that order. -/
abbrev State := Fin 3 → ℝ

/-- The thirteen positive parameters of `GlioblastomaImmune.field`. -/
structure Parameters where
  /-- Tumor growth rate. -/
  lam : ℝ
  /-- Tumor carrying capacity. -/
  cMax : ℝ
  /-- Killing rate. -/
  η : ℝ
  /-- T-cell activation. -/
  aT : ℝ
  /-- Tumor-stimulated T-cell recruitment. -/
  sT : ℝ
  /-- Checkpoint inhibition. -/
  ρ : ℝ
  /-- Relative expression coefficient. -/
  εC : ℝ
  /-- Suppression coefficient. -/
  r : ℝ
  /-- T-cell loss rate. -/
  dT : ℝ
  /-- Suppressor-cell recruitment. -/
  sM : ℝ
  /-- Suppressor-cell expansion rate. -/
  α : ℝ
  /-- Half-saturation count. -/
  q : ℝ
  /-- Suppressor-cell loss rate. -/
  dM : ℝ
  /-- The growth rate is positive. -/
  lam_pos : 0 < lam
  /-- The carrying capacity is positive. -/
  cMax_pos : 0 < cMax
  /-- The killing rate is positive. -/
  η_pos : 0 < η
  /-- T-cell activation is positive. -/
  aT_pos : 0 < aT
  /-- The T-cell recruitment coefficient is positive. -/
  sT_pos : 0 < sT
  /-- The checkpoint coefficient is positive. -/
  ρ_pos : 0 < ρ
  /-- The relative expression coefficient is positive. -/
  εC_pos : 0 < εC
  /-- The suppression coefficient is positive. -/
  r_pos : 0 < r
  /-- The T-cell loss rate is positive. -/
  dT_pos : 0 < dT
  /-- The suppressor-cell recruitment coefficient is positive. -/
  sM_pos : 0 < sM
  /-- The expansion rate is positive. -/
  α_pos : 0 < α
  /-- The half-saturation count is positive. -/
  q_pos : 0 < q
  /-- The suppressor-cell loss rate is positive. -/
  dM_pos : 0 < dM

/-- The model vector field at the bundled parameters. -/
abbrev Parameters.rhs (P : Parameters) :=
  field P.lam P.cMax P.η P.aT P.sT P.ρ P.εC P.r P.dT P.sM P.α P.q P.dM

/-- All three coordinates of a state are strictly positive. -/
def Positive (x : State) := ∀ i, 0 < x i

/-- A solution on the nonnegative half-line, using the right derivative at zero. -/
abbrev Solution (P : Parameters) (u : ℝ → State) :=
  IsMIntegralCurveOn (I := 𝓘(ℝ, State)) u P.rhs (Ici 0)

/-- Coordinatewise upper bounds along one trajectory, including the initial state. -/
def BoundedBy (u : ℝ → State) (b : State) := ∀ t : ℝ, 0 ≤ t → u t ≤ b

/-- The lower threshold for T cells computed from a proposed vector of upper bounds. -/
def Parameters.beta (P : Parameters) (b : State) :=
  P.aT / ((1 + P.ρ * b 1 * (b 1 + P.εC * b 0)) * (P.r * b 2 + P.dT))

/-- The tumor-free state with T-cell count `s`. -/
abbrev equilibrium (s : ℝ) : State := ![0, s, 0]

/-- The balance equation for a strictly positive tumor-free T-cell count. -/
def Root (P : Parameters) (s : ℝ) := 0 < s ∧ P.dT * P.ρ * s ^ 3 + P.dT * s = P.aT

/-- Existence of a positive tumor-free root, and stationarity for every such root. -/
theorem root_and_stationary (P : Parameters) :
    (∃ s, Root P s) ∧ ∀ s, Root P s → P.rhs (equilibrium s) = 0 := by
  obtain ⟨s, hs, he, hu, hz, _⟩ := tumourFree_equilibrium _ _ _ _ _ _ _ _ _ _ _ _ _
    P.lam_pos P.cMax_pos P.η_pos P.aT_pos P.sT_pos P.ρ_pos P.εC_pos P.r_pos P.dT_pos
    P.sM_pos P.α_pos P.q_pos P.dM_pos
  refine ⟨⟨s, hs, he⟩, fun t ht => ?_⟩
  rw [hu t ht.1 ht.2]
  exact ((hz (equilibrium s)).mpr rfl).2

/-- At every `t ≥ 0`, the derivative of each coordinate of a forward solution within
`[0, ∞)` equals the corresponding component of the vector field. This derivative is
two-sided for `t > 0` and right-sided at `t = 0`. -/
theorem Solution.component {P : Parameters} {u : ℝ → State} (h : Solution P u)
    (i : Fin 3) (t : ℝ) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => u s i) (P.rhs (u t) i) (Ici 0) t := by
  have hd : HasDerivWithinAt u (P.rhs (u t)) (Ici 0) t := (h t ht).hasFDerivWithinAt
  exact hasDerivWithinAt_pi.mp hd i

end Domains.Biology.Dynamics.GlioblastomaImmune.TrajectoryBound
