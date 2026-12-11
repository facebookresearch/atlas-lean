/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionInstability
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Nonlocal multi-species advection–diffusion energy

This module uses the same periodic lifts and unnormalized Lebesgue integrals as
`NonlocalAdvectionDiffusionInstability`. Only the real part of its complex-valued
convolution is needed for real densities. The solution predicate uses the original
nonlinear right-hand side, not the energy or gradient-flow identities.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy

open MeasureTheory Filter
open WantedExt.Biology.NonlocalAdvectionDiffusionInstabilityWanted
open scoped Topology ContDiff

variable {n N : ℕ}

-- Periodic, even, nonnegative detection kernel of `L¹` norm one on the period box.
def IsDetectionKernel (L : Fin n → ℝ) (K : Space n → ℝ) : Prop :=
  IsPeriodic L K ∧ Function.Even K ∧ (∀ x, 0 ≤ K x) ∧ IntegrableOn K (periodBox L) ∧
    (∫ x in periodBox L, |K x|) = 1

noncomputable def interactionPotential (L : Fin n → ℝ) (K : Space n → ℝ)
    (γ : Matrix (Fin N) (Fin N) ℝ) (u : Space n → Fin N → ℝ) (x : Space n) (i : Fin N) : ℝ :=
  ∑ j, γ i j * (torusConvolution L K (fun y => (u y j : ℂ)) x).re

/-- **Energy functional for symmetric nonlocal multi-species interactions.** For `N` real
species densities `u_i` on the rectangular flat torus with side lengths `L_h`, diffusion
rates `D_i`, kernel `K`, and interaction coefficients `γ_ij`, the energy is

$$E(u)=\int_{\mathbb T}\sum_i u_i\left(D_i\ln u_i+\frac12\sum_j\gamma_{ij}(K*u_j)\right)\,dx.$$

The integrals use unnormalized Lebesgue measure on one closed period box; `K*u_j` is the
periodic-lift convolution over the same box. The definition itself is total: Lean's logarithm
is zero at zero and takes the logarithm of the absolute value at negative arguments, and a
nonintegrable Bochner integrand has integral zero. The model uses positive periodic densities;
symmetry of the kernel and coefficients is used for dissipation, not to evaluate the energy.

Source: V. Giunta, T. Hillen, M. A. Lewis and J. R. Potts, *Detecting minimum energy states and
multi-stability in nonlocal advection–diffusion models for interacting species*, J. Math. Biol.
85 (2022), article 56, §3, Eq. (16), p. 7; generalizing the two-species energy of Potts and
Lewis (2019) as reported by Giunta et al., p. 3, doi:10.1007/s00285-022-01824-1. -/
noncomputable def interactionEnergy (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (u : Space n → Fin N → ℝ) : ℝ :=
  ∫ x in periodBox L, ∑ i, u x i *
    (D i * Real.log (u x i) + (1 / 2 : ℝ) * interactionPotential L K γ u x i)

noncomputable def chemicalPotential (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (u : Space n → Fin N → ℝ)
    (x : Space n) (i : Fin N) : ℝ :=
  D i * Real.log (u x i) + interactionPotential L K γ u x i

noncomputable def gradientFlowRHS (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (u : Space n → Fin N → ℝ)
    (x : Space n) (i : Fin N) : ℝ :=
  ∑ h, fderiv ℝ (fun y => u y i * (gradient (fun z => chemicalPotential L K D γ u z i) y) h)
    x (EuclideanSpace.single h 1)

noncomputable def energyDissipation (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (u : Space n → Fin N → ℝ) : ℝ :=
  ∫ x in periodBox L, ∑ i, u x i * ‖gradient (fun y => chemicalPotential L K D γ u y i) x‖ ^ 2

/- A positive classical trajectory has jointly `C¹` and spatially `C²` periodic densities
at positive times and solves the original PDE there. At zero this predicate requires
only spatial periodicity and positivity. -/
def IsPositiveClassicalTrajectory (L : Fin n → ℝ) (K : Space n → ℝ)
    (D : Fin N → ℝ) (γ : Matrix (Fin N) (Fin N) ℝ) (u : ℝ → Space n → Fin N → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → IsPeriodic L (u t) ∧ ∀ x i, 0 < u t x i) ∧
  ContDiffOn ℝ 1 (fun z : ℝ × Space n => u z.1 z.2) (Set.Ioi 0 ×ˢ Set.univ) ∧
  (∀ t : ℝ, 0 < t → ∀ i, ContDiff ℝ 2 (fun x => u t x i)) ∧
  ∀ (t : ℝ), 0 < t → ∀ x i, HasDerivAt (fun s => (u s x i : ℂ))
    (nonlinearRHS L K D γ (fun y j => (u t y j : ℂ)) x i) t

/- The positive-time densities have an `L¹` trace at zero, species by species.
This does not assume spatial smoothness at time zero. -/
def HasInitialL1Trace (L : Fin n → ℝ) (u : ℝ → Space n → Fin N → ℝ) : Prop :=
  ∀ i, IntegrableOn (fun x => u 0 x i) (periodBox L) ∧
    Tendsto (fun t => ∫ x in periodBox L, |u t x i - u 0 x i|)
      (nhdsWithin 0 (Set.Ioi (0 : ℝ))) (nhds 0)

end Domains.Biology.PatternFormation.NonlocalAdvectionDiffusionEnergy
