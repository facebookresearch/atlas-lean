/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

@[expose] public section

namespace MathlibExt.Dynamics.VicsekModelWanted

open MeasureTheory
open scoped BigOperators

/-- Positions and real representatives of headings for a finite population on the square torus.
For `0 < L`, each periodic coordinate has a unique representative in `[0, L)`. -/
structure State (N : ℕ) (L : ℝ) where
  position : Fin N → AddCircle L × AddCircle L
  heading : Fin N → ℝ

/-- For `0 < L`, Euclidean distance on the square torus, using the shortest periodic displacement in
each coordinate; at `L = 0` each `AddCircle L` is the real line. The product metric itself would
give the sup distance. -/
noncomputable def periodicDistance (L : ℝ) (p q : AddCircle L × AddCircle L) : ℝ :=
  Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2)

/-- The unit vector with heading `θ`. -/
noncomputable abbrev headingVector (θ : ℝ) : ℂ := (Circle.exp θ : ℂ)

theorem norm_headingVector (θ : ℝ) : ‖headingVector θ‖ = 1 :=
  Circle.norm_coe (Circle.exp θ)

/-- The polarization order parameter: the magnitude of the population's heading resultant
divided by the population size. Its range for `N ≥ 2` is proved in `polarization_mem_Icc`. -/
noncomputable def polarization (N : ℕ) (L : ℝ) (s : State N L) : ℝ :=
  ‖∑ j : Fin N, headingVector (s.heading j)‖ / (N : ℝ)

theorem polarization_mem_Icc (N : ℕ) (hN : 2 ≤ N) (L : ℝ) (s : State N L) :
    polarization N L s ∈ Set.Icc 0 1 := by
  have hpos : 0 < (N : ℝ) :=
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) hN)
  unfold polarization
  refine ⟨div_nonneg (norm_nonneg _) (le_of_lt hpos), (div_le_one hpos).2 ?_⟩
  calc
    ‖∑ j : Fin N, headingVector (s.heading j)‖ ≤
        ∑ j : Fin N, ‖headingVector (s.heading j)‖ := norm_sum_le _ _
    _ = (N : ℝ) := by simp

/-- The closed metric interaction neighborhood, including particles exactly at distance `R`
and the particle itself when `R > 0`. -/
noncomputable def neighbors (N : ℕ) (L R : ℝ) (s : State N L) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => periodicDistance L (s.position i) (s.position j) ≤ R

/-- The circular mean heading: the argument of the sum of unit heading vectors. For `R ≥ 0` the
particle is its own neighbor, so dividing by the neighborhood size leaves the direction unchanged;
for `R < 0` there are no neighbors. We totalize exact cancellation and empty sums by using the
library convention `Complex.arg 0 = 0`. -/
noncomputable def meanHeading (N : ℕ) (L R : ℝ) (s : State N L) (i : Fin N) : ℝ :=
  Complex.arg (∑ j ∈ neighbors N L R s i, headingVector (s.heading j))

/-- For `L > 0`, `v > 0` and `Δt > 0`, constant-speed propulsion followed by periodic
wrapping, using the heading at the old step. -/
noncomputable def advancePosition (L v Δt θ : ℝ) (p : AddCircle L × AddCircle L) :
    AddCircle L × AddCircle L :=
  (p.1 + (v * Δt * Real.cos θ : ℝ), p.2 + (v * Δt * Real.sin θ : ℝ))

/-- The Vicsek model, with deterministic initial data and a supplied i.i.d. angular-noise field.
At step `t + 1`, headings align with the circular mean in the closed radius-`R` neighborhood at
step `t`, including boundary particles and self, then receive the angular increment
`η * ξ (t, i)`. Each `ξ (t, i)` is uniform on `[-1/2, 1/2]`, so the angular noise has full width
`η`; at `η = 0` every increment is zero. Independence is joint across all particle/time indices.
Positions advance with speed `v` and time step `Δt` using the old heading, with periodic
boundaries. Positive box length, speed and time step are explicit. The polarization order
parameter is `polarization N L (trajectory t ω)`, with range proved in `polarization_mem_Icc`.

Sources: T. Vicsek, A. Czirók, E. Ben-Jacob, I. Cohen and O. Shochet, "Novel type of phase
transition in a system of self-driven particles", Physical Review Letters 75 (1995), 1226–1229,
Equations (1)–(3), https://doi.org/10.1103/PhysRevLett.75.1226; H. Chaté, F. Ginelli, G. Grégoire
and F. Raynaud, "Collective motion of self-propelled particles interacting without cohesion",
Physical Review E 77 (2008), 046113, Section II, https://doi.org/10.1103/PhysRevE.77.046113.

This statement uses old-heading transport, a closed interaction disk including self, and zero
heading at exact vector cancellation as explicit conventions. Headings are real representatives;
all direction-dependent expressions are `2π`-periodic. -/
public def_wanted vicsekTrajectory
    (N : ℕ) (hN : 2 ≤ N) (L v Δt R η : ℝ)
    (hL : 0 < L) (hv : 0 < v) (hΔt : 0 < Δt) (hR : 0 < R)
    (hη : η ∈ Set.Icc 0 (2 * Real.pi))
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : ℕ × Fin N → Ω → ℝ)
    (hIndependent : ProbabilityTheory.iIndepFun ξ P)
    (hUniform : ∀ k : ℕ × Fin N,
      pdf.IsUniform (ξ k) (Set.Icc (-(1 / 2 : ℝ)) (1 / 2 : ℝ)) P volume)
    (initial : State N L) :
    {trajectory : ℕ → Ω → State N L //
      (∀ ω, trajectory 0 ω = initial) ∧
      (∀ t ω i, (trajectory (t + 1) ω).heading i =
        meanHeading N L R (trajectory t ω) i + η * ξ (t, i) ω) ∧
      (∀ t ω i, (trajectory (t + 1) ω).position i =
        advancePosition L v Δt ((trajectory t ω).heading i) ((trajectory t ω).position i))}

end MathlibExt.Dynamics.VicsekModelWanted
