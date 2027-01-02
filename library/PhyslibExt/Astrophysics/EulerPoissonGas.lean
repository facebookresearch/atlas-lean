/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FinCases
import MathlibExt.Probability.Diffusion.KolmogorovEquations

/-!
# Euler–Poisson equations for a gas

Mass conservation has equivalent flux and material forms for a classical self-gravitating gas.

## i. Overview

A compressible, inviscid gas moves under pressure and gravity, without magnetic forces.
The gravitational potential either responds to the gas density or stays fixed at a prescribed
background. In either case one chooses a thermal law for the entire flow.

## ii. Key results

- `GravityGas.solution` gives the self-gravitating model.
- `GravityGas.cowling` replaces Poisson's equation with a fixed potential.
- `GravityGas.laws` gives the material form and two barotropic pressure laws.

## iii. Table of contents

- A. Fields and derivatives
- B. Thermal and mechanical laws
- C. Conservation of mass along the flow

## iv. References

The sources for the laws are listed with their definitions. The conversion of the mass
balance uses the coordinate product rule `MathlibExt.Probability.FokkerPlanck.pderiv_mul`.
-/

@[expose] public section

open Real Set
open PhyslibExt.Electromagnetism.SeparableVacuumMaxwell
open MathlibExt.Probability.FokkerPlanck (pderiv pderiv_mul)

namespace GravityGas

/-! ## A. Fields and derivatives -/

/-- Three Cartesian space coordinates. -/
abbrev X := Fin 3 → ℝ

/-- An event, with time first and position second. -/
abbrev S := ℝ × X

/-- A real scalar field on events. -/
abbrev F := S → ℝ

/-- A velocity or flux field, indexed by Cartesian component. -/
abbrev U := Fin 3 → F

/-- Spatial partial at fixed time, using `MathlibExt.Probability.FokkerPlanck.pderiv`.
It is zero if the spatial slice has no Fréchet derivative. -/
noncomputable def dx (i : Fin 3) (f : F) (x : S) : ℝ := pderiv i (fun y ↦ f (x.1, y)) x.2

/-- Material derivative $D_t f=\partial_t f+u\cdot\nabla f$ in the flow $u$. The time
partial at fixed position is zero where that derivative does not exist. -/
noncomputable def adv (u : U) (f : F) (x : S) : ℝ :=
  deriv (fun t ↦ f (t, x.2)) x.1 + ∑ i, u i x * dx i f x

/-- Spatial divergence in the three Cartesian coordinates. Each absent coordinate derivative
contributes zero, as in `PhyslibExt.Electromagnetism.SeparableVacuumMaxwell.spaceDivergence`. -/
noncomputable def divergence (u : U) (x : S) : ℝ :=
  spaceDivergence (fun t a b c i ↦ u i (t, ![a, b, c])) x.1 (x.2 0) (x.2 1) (x.2 2)

/-- At fixed time, the derivative in direction $i$ of the spatial partial in direction $j$.
`MetaMathlibExt.partialDeriv` gives zero when the line derivative does not exist. -/
noncomputable def dxx (i j : Fin 3) (φ : F) (x : S) : ℝ :=
  MetaMathlibExt.partialDeriv (fun y ↦ dx j φ (x.1, y)) i x.2

/-- Spatial Laplacian, the sum of the three pure second spatial partials. -/
noncomputable def lap (φ : F) (x : S) : ℝ := ∑ i, dxx i i φ x

/-- The density, pressure, velocity components and potential are $C^1$ on the event domain.
Density and pressure are positive there. On any set $D$, `second` requires all nine spatial
coordinate derivatives of the functions `dx j φ` to exist on $D$ and be continuous there.
`dx` is zero where the spatial Fréchet derivative does not exist. On open $D$, as in
`GravityGas.laws`, these nine derivatives are the classical second spatial partials of the
potential. No second derivative involving time is required. -/
structure Regular (D : Set S) (ρ p φ : F) (u : U) : Prop where
  rho : ContDiffOn ℝ 1 ρ D
  pressure : ContDiffOn ℝ 1 p D
  speed : ∀ i, ContDiffOn ℝ 1 (u i) D
  potential : ContDiffOn ℝ 1 φ D
  second : ∀ i j, ContinuousOn (dxx i j φ) D ∧ ∀ x ∈ D,
    HasDerivAt (fun a : ℝ ↦ dx j φ (x.1, x.2 + a • (Pi.single i 1 : X))) (dxx i j φ x) 0
  positive : ∀ x ∈ D, 0 < ρ x ∧ 0 < p x

/-! ## B. Thermal and mechanical laws -/

/-- The perfect-gas pressure equation $D_t p=-\gamma p\,\nabla\cdot u$ on $D$ with one
heat-capacity ratio $\gamma>1$. No entropy field or second pressure law is imposed.

Source: F. Wilczyński, D. W. Hughes and E. Kersalé, *Magnetic buoyancy instability and the
anelastic approximation: regime of validity and relationship with compressible and Boussinesq
descriptions*, J. Fluid Mech. 942 (2022), A46, §2.1, pp. 5–6, (2.1)–(2.5) and the paragraph
below (2.5), for the pressure law at zero magnetic field, without the layer geometry
(not read; unverified). -/
def adiabatic (D : Set S) (u : U) (p : F) (γ : ℝ) : Prop :=
  1 < γ ∧ ∀ x ∈ D, adv u p x = -γ * p x * divergence u x

/-- A $C^1$ specific entropy $s$ on $D$ obeys $D_t s=0$ and $p=P(\rho,s)$ there. The state
law $P$ is $C^1$ on an open set containing all attained pairs $(\rho,s)$.

Source: P. J. Morrison, T. Andreussi and F. Pegoraro, *Lagrangian and Dirac constraints for
the ideal incompressible fluid and magnetohydrodynamics*, J. Plasma Phys. 86 (2020), 835860301,
§3.1, p. 16, text around (3.11), and §3.3, p. 18, immediately after (3.22), for entropy
transport and the pressure law before imposing incompressibility (not read; unverified). -/
def entropy (D : Set S) (u : U) (ρ p s : F) (P : ℝ × ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 s D ∧
  (∃ V, IsOpen V ∧ ContDiffOn ℝ 1 P V ∧ ∀ x ∈ D, (ρ x, s x) ∈ V) ∧
  ∀ x ∈ D, adv u s x = 0 ∧ p x = P (ρ x, s x)

/-- Pressure is $P(\rho)$ on $D$, with $P$ of class $C^1$ on one open interval containing
all attained densities. This pressure prescription replaces the evolution equations for
pressure or entropy.

Source: J. M. Stone, T. A. Gardiner, P. Teuben, J. F. Hawley and J. B. Simon, *Athena: A New
Code for Astrophysical MHD*, Astrophys. J. Suppl. Ser. 178 (2008), 137–177, §2, p. 138,
paragraph following (5), for the barotropic alternative and its isothermal example
(not read; unverified). -/
def barotropic (D : Set S) (ρ p : F) (P : ℝ → ℝ) : Prop :=
  ∃ J : Set ℝ, IsOpen J ∧ J.OrdConnected ∧ ContDiffOn ℝ 1 P J ∧
    ∀ x ∈ D, ρ x ∈ J ∧ p x = P (ρ x)

/-- One thermal law holds throughout $D$: adiabatic pressure evolution, entropy transport
with a state law, or a barotropic pressure prescription. The alternatives need not be disjoint. -/
def thermal (D : Set S) (ρ p : F) (u : U) : Prop :=
  (∃ γ, adiabatic D u p γ) ∨ (∃ s P, entropy D u ρ p s P) ∨ ∃ P, barotropic D ρ p P

/-- Inviscid momentum balance $\rho D_t u=-\nabla p-\rho\nabla\Phi$ in each component on $D$. -/
def momentum (D : Set S) (ρ p φ : F) (u : U) : Prop :=
  ∀ x ∈ D, ∀ i, ρ x * adv u (u i) x = -dx i p x - ρ x * dx i φ x

/-- Local mass conservation $\partial_t\rho+\nabla\cdot(\rho u)=0$ throughout $D$. -/
def mass (D : Set S) (ρ : F) (u : U) : Prop :=
  ∀ x ∈ D, deriv (fun t ↦ ρ (t, x.2)) x.1 + divergence (fun i ↦ ρ * u i) x = 0

/-- **Euler–Poisson gas.** A compressible gas with no viscosity or magnetic forces has positive
mass density $\rho$ and pressure $p$, velocity $u$ and gravitational potential $\Phi$. On the
event domain $D$ these fields are $C^1$ in the sense of `ContDiffOn`. `Regular.second` requires
continuous spatial coordinate derivatives of `dx j φ` on $D$. On open $D$ these are the
classical second spatial partials of $\Phi$. With $G>0$ and $D_t=\partial_t+u\cdot\nabla$,
the balances are

$$
\partial_t\rho+\nabla\cdot(\rho u)=0,\qquad
\rho D_t u=-\nabla p-\rho\nabla\Phi,\qquad \Delta\Phi=4\pi G\rho.
$$

Choose one law on all of $D$: `adiabatic` with a constant heat-capacity ratio $\gamma>1$,
`entropy` for transported specific entropy and a state law, or `barotropic` for pressure as a
function of density alone. `GravityGas.laws` takes $D$ to be an open time interval times an
open spatial region and includes the isothermal and polytropic examples. The alternative
`GravityGas.cowling` keeps a prescribed potential rather than imposing Poisson's equation.

Source: G. I. Ogilvie, *Astrophysical fluid dynamics*, J. Plasma Phys. 82 (2016), 205820301,
§2.1 on p. 5 and §2.2 on pp. 5–6, (2.2); on p. 7, §§2.4–2.6, (2.7)–(2.8), (2.10), (2.12)
and the paragraph after (2.13); §§2.7–2.8, pp. 8–9, (2.14)–(2.16), (2.20)–(2.21) and the
cases following (2.22) (not read; unverified).

Source: P. D. Mullen, T. Hanawa and C. F. Gammie, *An Extension of the Athena++ Framework for
Fully Conservative Self-gravitating Hydrodynamics*, Astrophys. J. Suppl. Ser. 252 (2021), 30,
§2.1, p. 2, (1)–(3), (6), for the balances in momentum variables; §4.1, p. 8, (82) and the
following paragraph for the polytrope with index Γ equal to γ, not the modified gravitational
source of the sheet (not read; unverified). -/
def solution (D : Set S) (G : ℝ) (ρ p φ : F) (u : U) : Prop :=
  0 < G ∧ Regular D ρ p φ u ∧ mass D ρ u ∧ momentum D ρ p φ u ∧
    (∀ x ∈ D, lap φ x = 4 * π * G * ρ x) ∧ thermal D ρ p u

/-- The Cowling approximation retains regularity, mass, momentum and one thermal law, but
fixes $\Phi(t,x)$ to a prescribed background $B(x)$ on $D$ instead of imposing Poisson's
equation for a response to the gas density.

Source: S. Chandrasekhar, *A General Variational Principle Governing the Radial and the
Non-Radial Oscillations of Gaseous Masses*, Astrophys. J. 139 (1964), 664–674, p. 671,
paragraph between (45) and (46), for stellar oscillations (not read; unverified). -/
def cowling (D : Set S) (B : X → ℝ) (ρ p φ : F) (u : U) : Prop :=
  Regular D ρ p φ u ∧ mass D ρ u ∧ momentum D ρ p φ u ∧ thermal D ρ p u ∧
  ∀ x ∈ D, φ x = B x.2

/-! ## C. Conservation of mass along the flow -/

-- Changing just one coordinate has derivative the corresponding basis vector.
private lemma divergence_eq_sum (u : U) (x : S)
    (hu : ∀ i, DifferentiableAt ℝ (fun y ↦ u i (x.1, y)) x.2) :
    divergence u x = ∑ i, dx i (u i) x := by
  have coords (v : X) : ![v 0, v 1, v 2] = v := by
    funext i
    fin_cases i <;> rfl
  have e (i : Fin 3) : dx i (u i) x = deriv (fun a ↦
      let v := Function.update x.2 i a
      u i (x.1, ![v 0, v 1, v 2])) (x.2 i) := by
    simp only [coords]
    exact ((hu i).hasFDerivAt.comp_hasDerivAt_of_eq _ (hasDerivAt_update x.2 i (x.2 i))
      (by simp)).deriv.symm
  simp [divergence, spaceDivergence, Fin.sum_univ_three, e, Function.update_apply]

private lemma flux (ρ : F) (u : U) (x : S) (hρ : DifferentiableAt ℝ ρ x)
    (hu : ∀ i, DifferentiableAt ℝ (u i) x) :
    deriv (fun t ↦ ρ (t, x.2)) x.1 + divergence (fun i ↦ ρ * u i) x =
      adv u ρ x + ρ x * divergence u x := by
  have slice := (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2).differentiableAt
  have a : DifferentiableAt ℝ (fun y ↦ ρ (x.1, y)) x.2 := hρ.comp x.2 slice
  have b (i) : DifferentiableAt ℝ (fun y ↦ u i (x.1, y)) x.2 := (hu i).comp x.2 slice
  have c (i) : DifferentiableAt ℝ (fun y ↦ (ρ * u i) (x.1, y)) x.2 :=
    (a.hasFDerivAt.mul (b i).hasFDerivAt).differentiableAt
  have prod (i) : dx i (ρ * u i) x = u i x * dx i ρ x + ρ x * dx i (u i) x := by
    rw [mul_comm (u i x)]
    exact pderiv_mul a (b i) i
  rw [divergence_eq_sum _ x c, divergence_eq_sum _ x b]
  simp only [adv, prod, Finset.sum_add_distrib, Finset.mul_sum, add_assoc]

/-- **Euler–Poisson equations in material form.** On an open time interval $I$ and open
spatial region $V$, the self-gravitating system is unchanged if one replaces the flux form of
mass conservation by $D_t\rho=-\rho\nabla\cdot u$. It still requires $G>0$, `Regular`, the
momentum and Poisson equations and one of the three thermal laws. The time interval hypothesis
keeps the model's domain; the equivalence needs only openness.

In the Cowling model the potential perturbation relative to the prescribed background is
zero. For any positive density field, $p=c_T^2\rho$ with constant sound speed $c_T>0$ and
$p=K\rho^\gamma$ with common $K>0$ and $\gamma>1$ both satisfy `barotropic`. The signs on the
constants specify the physical examples, not conditions needed for differentiability on
positive densities.

Source: derived here from `GravityGas.solution`, `GravityGas.cowling`, the coordinate product
rule `MathlibExt.Probability.FokkerPlanck.pderiv_mul` and `ContDiffOn.rpow`. -/
theorem laws {I : Set ℝ} {V : Set X} (hI : IsOpen I) (_hi : I.OrdConnected) (hV : IsOpen V)
    (G : ℝ) (ρ p φ : F) (u : U) (B : X → ℝ) :
    let D := I ×ˢ V
    (solution D G ρ p φ u ↔ 0 < G ∧ Regular D ρ p φ u ∧
      (∀ x ∈ D, adv u ρ x = -ρ x * divergence u x) ∧ momentum D ρ p φ u ∧
      (∀ x ∈ D, lap φ x = 4 * π * G * ρ x) ∧ thermal D ρ p u) ∧
    (cowling D B ρ p φ u → ∀ x ∈ D, (φ - (fun z : S ↦ B z.2)) x = 0) ∧
    (∀ c : ℝ, 0 < c → (∀ x ∈ D, 0 < ρ x) →
      barotropic D ρ (fun x ↦ c ^ 2 * ρ x) (fun a ↦ c ^ 2 * a)) ∧
    ∀ K γ : ℝ, 0 < K → 1 < γ → (∀ x ∈ D, 0 < ρ x) →
      barotropic D ρ (fun x ↦ K * ρ x ^ γ) (fun a ↦ K * a ^ γ) := by
  intro D
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold solution
    refine and_congr_right fun _ ↦ and_congr_right fun h ↦ and_congr_left fun _ ↦ ?_
    unfold mass
    refine forall_congr' fun x ↦ forall_congr' fun hx ↦ ?_
    have nh := (hI.prod hV).mem_nhds hx
    rw [flux ρ u x (h.rho.contDiffAt nh).differentiableAt_one
      (fun i ↦ ((h.speed i).contDiffAt nh).differentiableAt_one), add_eq_zero_iff_eq_neg, neg_mul]
  · exact fun hc x hx ↦ sub_eq_zero.mpr (hc.2.2.2.2 x hx)
  · intro c _ hρ
    exact ⟨Ioi 0, isOpen_Ioi, ordConnected_Ioi, contDiffOn_const.mul contDiffOn_id,
      fun x hx ↦ ⟨hρ x hx, rfl⟩⟩
  · intro K γ _ _ hρ
    have pow : ContDiffOn ℝ 1 (fun a : ℝ ↦ a ^ γ) (Ioi 0) :=
      contDiffOn_id.rpow contDiffOn_const (fun _ ha ↦ ne_of_gt ha)
    exact ⟨Ioi 0, isOpen_Ioi, ordConnected_Ioi, contDiffOn_const.mul pow,
      fun x hx ↦ ⟨hρ x hx, rfl⟩⟩

end GravityGas
