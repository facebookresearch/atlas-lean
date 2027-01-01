/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.ODE.DiscreteDelay
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-!
# Delayed malaria with standard incidence

The coordinates are counts of susceptible and infected hosts, followed by susceptible and
infected vectors. Only the inflow into infected hosts uses an earlier state. Time and the
incubation lag have the same units, and the lag can be zero.

Page credit: S. Guo, M. He and J.-A. Cui, *Global stability of a time-delayed malaria model
with standard incidence rate*, arXiv:2210.17251 (2022), §2 (not read; unverified).
-/

@[expose] public section

noncomputable section

open Set MathlibExt.Analysis.ODE.DiscreteDelay

namespace Domains.Biology.Epidemiology.DelayedMalaria

/-- Counts in the order `Sₕ, Iₕ, Sᵥ, Iᵥ`. -/
abbrev State := Fin 4 → ℝ

/-- Positive host and vector recruitment `b, a`, mortality `m, n`, and transmission rates
`c` to hosts and `k` to vectors, with a nonnegative incubation delay `τ`. -/
structure Parameters where
  b : ℝ
  a : ℝ
  m : ℝ
  n : ℝ
  c : ℝ
  k : ℝ
  τ : ℝ
  hb : 0 < b
  ha : 0 < a
  hm : 0 < m
  hn : 0 < n
  hc : 0 < c
  hk : 0 < k
  hτ : 0 ≤ τ

/-- Total vector population. -/
def total (x : State) : ℝ := x 2 + x 3

/-- A state is nonnegative with a strictly positive vector population. -/
def Admissible (x : State) : Prop := (∀ i, 0 ≤ x i) ∧ 0 < total x

/-- The infected fraction among vectors, used only with positive vector total. -/
def fraction (x : State) : ℝ := x 3 / total x

namespace Parameters

variable (p : Parameters)

/-- Host incidence at the current vector prevalence. -/
def hostFlow (x : State) : ℝ := p.c * fraction x * x 0

/-- Mass-action incidence in vectors. -/
def vectorFlow (x : State) : ℝ := p.k * x 1 * x 2

/-- Rates at the current state `x` and the state `y` one incubation delay earlier.
The delay shifts the inflow into infected hosts but not the loss from susceptible hosts. -/
def field (x y : State) : State :=
  ![p.b - p.hostFlow x - p.m * x 0, p.hostFlow y - p.m * x 1,
    p.a - p.vectorFlow x - p.n * x 2, p.vectorFlow x - p.n * x 3]

/-- A continuous admissible initial segment, with no constraint outside `[-τ,0]`. -/
def History (h : ℝ → State) : Prop :=
  ContinuousOn h (Icc (-p.τ) 0) ∧ ∀ t ∈ Icc (-p.τ) 0, Admissible (h t)

/-- An admissible continuous solution with the prescribed history and the right derivative
given by the field at every nonnegative time. -/
structure Solution (h x : ℝ → State) : Prop extends
    IsDelaySolution (fun _ u v => p.field u (v ())) (fun _ : Unit => p.τ) p.τ h x where
  /-- The trajectory takes values in the model's state space. -/
  admissible : ∀ t ≥ -p.τ, Admissible (x t)

variable {p} {h x : ℝ → State}

/-- The solution equals the history at time zero. -/
theorem Solution.initial (hx : p.Solution h x) : x 0 = h 0 :=
  hx.eqOn_history ⟨neg_nonpos.mpr p.hτ, le_rfl⟩

/-- Coordinate form of the right derivative along a solution, including time zero. -/
theorem Solution.rate (hx : p.Solution h x) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => x s i) (p.field (x t) (x (t - p.τ)) i) (Ici t) t :=
  hasDerivWithinAt_pi.mp (hx.hasDerivWithinAt t ht) i

/-- Continuity of a coordinate on any part of the given history and its continuation. -/
theorem Solution.coord (hx : p.Solution h x) (i : Fin 4) {s : Set ℝ} (hs : s ⊆ Ici (-p.τ)) :
    ContinuousOn (fun t => x t i) s :=
  (continuous_apply i).comp_continuousOn (hx.continuousOn.mono hs)

end Parameters

end Domains.Biology.Epidemiology.DelayedMalaria
