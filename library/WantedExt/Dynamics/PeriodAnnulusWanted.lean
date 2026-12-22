/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import MathlibExt.Analysis.ODE.PlanarFlowStability
public import MathlibExt.Dynamics.PoincareBendixson

@[expose] public section

namespace WantedExt.Dynamics.PeriodAnnulusWanted

open Set
open MathlibExt.Analysis.ODE.PlanarFlowStability
open MathlibExt.Dynamics.PoincareBendixsonWanted.Dynamics

/-- **Period annulus.** For `f : ℝ² → ℝ²` and `D, A ⊆ ℝ²`, the set `A` is a period annulus of
`ẋ = f(x)` in `D` when `A ⊆ D`, `A` is homeomorphic to the open circular annulus
`{x ∈ ℝ² | 1 < ‖x‖ < 2}` for the Euclidean norm, and every `a ∈ A` is the initial point of a
nonconstant periodic integral curve of `f` defined on all of `ℝ`, with values in `D` and range
in `A`.
See Teschl, *Ordinary Differential Equations and Dynamical Systems*, §12.4, p. 324. -/
def IsPeriodAnnulus (f : (ℝ × ℝ) → ℝ × ℝ) (D A : Set (ℝ × ℝ)) : Prop :=
  A ⊆ D ∧
    Nonempty (Homeomorph A {x : Plane // 1 < ‖x‖ ∧ ‖x‖ < 2}) ∧
    ∀ a ∈ A, ∃ γ : ℝ → ℝ × ℝ,
      IsPeriodicOrbit f D γ ∧ γ 0 = a ∧ range γ ⊆ A

/-- **Period annulus of a planar system and its period function.** Let `D ⊆ ℝ²` be open
and let `f : ℝ² → ℝ²` be continuously differentiable on `D`. A set `A` is a period
annulus of `ẋ = f(x)` in `D` when `A ⊆ D`, `A` is homeomorphic to the open circular
annulus `{x : ℝ² | 1 < ‖x‖ < 2}`, and every `a ∈ A` is the initial point of a
nonconstant periodic integral curve defined on all of `ℝ` whose range stays in `A`.
There is a period function `T : A → ℝ`: for every such curve through `a`, `T(a)` is a
period and the least positive return time to `a`.

Source: Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*,
AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4,
p. 324, immediately after (12.43); §6.2, p. 188, standing setting after (6.7),
with the continuously differentiable vector-field convention.
https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=335 -/
def_wanted periodFunction (f : (ℝ × ℝ) → ℝ × ℝ) (D : Set (ℝ × ℝ))
    (hD : IsOpen D) (hf : ContDiffOn ℝ 1 f D)
    (A : Set (ℝ × ℝ)) (hA : IsPeriodAnnulus f D A) :
    {T : A → ℝ // ∀ (a : A) (γ : ℝ → ℝ × ℝ),
      IsPeriodicOrbit f D γ → γ 0 = a.val → range γ ⊆ A →
        Function.Periodic γ (T a) ∧
          IsLeast {t : ℝ | 0 < t ∧ γ t = a.val} (T a)}

end WantedExt.Dynamics.PeriodAnnulusWanted
