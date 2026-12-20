/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.CompMul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diffusive scaling of a Boussinesq layer

## i. Coordinates and equations

Coordinate zero is time and the next three are Cartesian spatial coordinates, with the last
one pointing upwards. The momentum equation includes pressure, viscosity and thermal buoyancy.
The model also imposes incompressibility and heat advection–diffusion.

## ii. Scaling

For layer depth `H` the diffusion time is `H²/κ`. The velocity scale is `κ/H`, the pressure
scale is `ρ₀κν/H²`, and a temperature is `T₀ + ΔT θ`. We compare the two differential equations
at corresponding points. Mathlib takes derivatives to be zero where undefined; for classical
fields the operators here are ordinary partial derivatives. This is a change of variables,
not an existence or stability theorem. No critical Rayleigh number is asserted.

## iii. References

- [J. K. Hunter, *Notes on Partial Differential Equations*][hunter2014pde]
- [J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*][lebl2026basic2]
- [D. H. Rothman, *Nonlinear Dynamics: Chaos, Lectures 17–18*][rothman2022lec1718]
- [D. Slinn, *Hydrodynamic Stability, Lecture 11*][slinn2020lecture11]
-/

@[expose] public section

namespace EarthScience.Boussinesq

/-- A real-valued scalar field $f : \mathbb{R}^4 \to \mathbb{R}$ on one time coordinate
(index $0$) and three spatial coordinates (indices $1, 2, 3$).

Source: derived here. -/
abbrev ScalarField := (Fin 4 → ℝ) → ℝ

/-- For a coordinate $i \in \{0, 1, 2, 3\}$, a scalar field $f : \mathbb{R}^4 \to \mathbb{R}$,
and a point $z \in \mathbb{R}^4$, the partial derivative $\partial_i f(z)$ defined as the
derivative of $a \mapsto f(z[i \mapsto a])$ at $z_i$, taking the value $0$ where that
derivative does not exist.

Source: [J. Lebl, *Basic Analysis II: Introduction to Real Analysis, Volume II*
(§8.3.2, Definition 8.3.8, p. 39)][lebl2026basic2] (extended to all of $\mathbb{R}^4$ with
value $0$ where the derivative does not exist). -/
noncomputable def partialAt (i : Fin 4) (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  deriv (fun a ↦ f (Function.update z i a)) (z i)

/-- For reals $H, \kappa$ and a spacetime point $z = (z_0, z_1, z_2, z_3) \in \mathbb{R}^4$,
the rescaled point $(\kappa z_0 / H^2, z_1 / H, z_2 / H, z_3 / H)$ (with division by $0$
evaluating to $0$ when $H = 0$), measuring time in diffusion times $H^2 / \kappa$ and each
spatial coordinate in layer depths $H$.

Source: [D. Slinn, *Hydrodynamic Stability, Lecture 11* (p. 2)][slinn2020lecture11]. -/
noncomputable def scaledPoint (H κ : ℝ) (z : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun i ↦ Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H) i * z i

/-- For reals $H, \kappa, c, A$, a scalar field $f : \mathbb{R}^4 \to \mathbb{R}$, and a
spacetime point $z \in \mathbb{R}^4$, the restored dimensional field
$z \mapsto c + A\,f(\tilde{z})$, where
$\tilde{z} = (\kappa z_0 / H^2, z_1 / H, z_2 / H, z_3 / H)$ (with division by $0$ evaluating
to $0$ when $H = 0$).

Source: derived here. -/
noncomputable def restore (H κ offset amplitude : ℝ) (f : ScalarField) : ScalarField :=
  fun z ↦ offset + amplitude * f (scaledPoint H κ z)

/-- For a scalar field $f : \mathbb{R}^4 \to \mathbb{R}$ and a spacetime point
$z \in \mathbb{R}^4$, the spatial Laplacian $\sum_{j=1}^{3} \partial_j (\partial_j f)(z)$,
omitting the time coordinate $0$.

Source: [J. K. Hunter, *Notes on Partial Differential Equations*
(Chapter 2, p. 19)][hunter2014pde] (restricted to the three spatial coordinates $1, 2, 3$). -/
noncomputable def laplacian (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  ∑ j : Fin 3, partialAt j.succ (partialAt j.succ f) z

/-- For a three-component velocity field $u = (u_1, u_2, u_3)$, a scalar field
$f : \mathbb{R}^4 \to \mathbb{R}$, and a spacetime point $z \in \mathbb{R}^4$, the material
derivative $\partial_0 f(z) + \sum_{j=1}^{3} u_j(z)\,\partial_j f(z)$.

Source: [D. H. Rothman, *Nonlinear Dynamics: Chaos, Lectures 17–18*
(§1.3.1, p. 6)][rothman2022lec1718]. -/
noncomputable def material (u : Fin 3 → ScalarField) (f : ScalarField) (z : Fin 4 → ℝ) : ℝ :=
  partialAt 0 f z + ∑ j : Fin 3, u j z * partialAt j.succ f z

/-- For real coefficients $c_{\mathrm{in}}$ (inertia), $c_p$ (pressure gradient), $\nu$
(viscosity), $c_b$ (buoyancy), $\kappa$ (thermal diffusivity), reference temperature
$T_{\mathrm{ref}}$, velocity field $u = (u_1, u_2, u_3)$, pressure $p$, temperature $T$, and
spacetime point $z \in \mathbb{R}^4$, the Boussinesq balance equations at $z$:
incompressibility $\sum_{j=1}^{3} \partial_j u_j(z) = 0$; for each spatial index
$j \in \{1, 2, 3\}$, the momentum balance
$c_{\mathrm{in}}\,(\partial_0 u_j + u \cdot \nabla u_j)(z) = -c_p\,\partial_j p(z) +
\nu\,\nabla^2 u_j(z) + c_b\,(T(z) - T_{\mathrm{ref}})\,\delta_{j, 3}$; and the heat equation
$(\partial_0 T + u \cdot \nabla T)(z) = \kappa\,\nabla^2 T(z)$.

Source: [D. H. Rothman, *Nonlinear Dynamics: Chaos, Lectures 17–18*
(§1.6.1, p. 16)][rothman2022lec1718] (parameterised by six real coefficients to cover both
the dimensional and nondimensional forms). -/
def EquationsAt (inertia pressure viscosity buoyancy diffusivity reference : ℝ)
    (u : Fin 3 → ScalarField) (p T : ScalarField) (z : Fin 4 → ℝ) : Prop :=
  (∑ j : Fin 3, partialAt j.succ (u j) z) = 0 ∧
  (∀ j : Fin 3, inertia * material u (u j) z = -pressure * partialAt j.succ p z +
      viscosity * laplacian (u j) z + buoyancy * (T z - reference) * (if j = 2 then 1 else 0)) ∧
  material u T z = diffusivity * laplacian T z

private lemma partial_restore (i : Fin 4) (H κ offset amplitude : ℝ) (f : ScalarField)
    (z : Fin 4 → ℝ) : partialAt i (restore H κ offset amplitude f) z =
    amplitude * (Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H) i) * partialAt i f (scaledPoint H κ z) := by
  let s : Fin 4 → ℝ := Fin.cases (κ / H ^ 2) (fun _ ↦ 1 / H)
  have upd (a : ℝ) : scaledPoint H κ (Function.update z i a) =
      Function.update (scaledPoint H κ z) i (s i * a) := by
    funext j
    by_cases h : j = i
    · subst j; simp [scaledPoint, s]
    · simp [scaledPoint, Function.update_of_ne h]
  unfold partialAt restore
  simp_rw [upd]
  rw [deriv_const_add, deriv_const_mul_field]
  have hd := deriv_comp_mul_left (s i) (fun a ↦ f (Function.update (scaledPoint H κ z) i a)) (z i)
  change deriv (fun a ↦ f (Function.update (scaledPoint H κ z) i (s i * a))) (z i) = _ at hd
  rw [hd]
  exact (mul_assoc _ _ _).symm

private lemma laplacian_restore (H κ offset A : ℝ) (f : ScalarField) (z : Fin 4 → ℝ) :
    laplacian (restore H κ offset A f) z = (A * (1 / H) * (1 / H)) *
      laplacian f (scaledPoint H κ z) := by
  unfold laplacian
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hf : partialAt j.succ (restore H κ offset A f) =
      restore H κ 0 (A * (1 / H)) (partialAt j.succ f) := by
    funext z; simp [partial_restore, restore]
  rw [hf, partial_restore]; simp

private lemma material_restore (H κ offset A : ℝ) (u : Fin 3 → ScalarField) (f : ScalarField)
    (z : Fin 4 → ℝ) : material (fun j ↦ restore H κ 0 (κ / H) (u j)) (restore H κ offset A f) z =
      (A * (κ / H ^ 2)) * material u f (scaledPoint H κ z) := by
  simp only [material, partial_restore, Fin.cases_zero, Fin.cases_succ, restore, zero_add,
    mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For positive reals $H, \kappa, \nu, \rho_0, \Delta T > 0$, reals $g, \alpha, T_0$,
velocity field $u = (u_1, u_2, u_3)$, pressure $p$, dimensionless temperature $\theta$, and
spacetime point $z \in \mathbb{R}^4$, the dimensional Boussinesq balance equations with
coefficients $(1, 1/\rho_0, \nu, g\alpha, \kappa)$ and reference temperature $T_0$ hold at $z$
for the rescaled fields $(\kappa / H)\,u(\tilde{z})$, $(\rho_0 \kappa \nu / H^2)\,p(\tilde{z})$,
and $T_0 + \Delta T\,\theta(\tilde{z})$ if and only if the nondimensional Boussinesq balance
equations with coefficients $(1/\mathrm{Pr}, 1, 1, \mathrm{Ra}, 1)$ and reference temperature
$0$ hold for $(u, p, \theta)$ at
$\tilde{z} = (\kappa z_0 / H^2, z_1 / H, z_2 / H, z_3 / H)$, where $\mathrm{Pr} = \nu / \kappa$
and $\mathrm{Ra} = g \alpha \Delta T H^3 / (\nu \kappa)$.

Source: the length, time, and velocity scales and the Prandtl and Rayleigh numbers follow
[D. Slinn, *Hydrodynamic Stability, Lecture 11* (p. 2)][slinn2020lecture11]; the pressure and
temperature scales and the nonlinear equivalence are derived here. -/
theorem diffusiveScaling {H κ ν ρ₀ ΔT g α : ℝ} (hH : 0 < H) (hκ : 0 < κ)
    (hν : 0 < ν) (hρ : 0 < ρ₀) (hT : 0 < ΔT) (T₀ : ℝ)
    (u : Fin 3 → ScalarField) (p θ : ScalarField) (z : Fin 4 → ℝ) :
    EquationsAt 1 (1 / ρ₀) ν (g * α) κ T₀ (fun j ↦ restore H κ 0 (κ / H) (u j))
        (restore H κ 0 (ρ₀ * κ * ν / H ^ 2) p) (restore H κ T₀ ΔT θ) z ↔
    EquationsAt (1 / (ν / κ)) 1 1 (g * α * ΔT * H ^ 3 / (ν * κ)) 1 0
        u p θ (scaledPoint H κ z) := by
  unfold EquationsAt
  simp only [partial_restore, Fin.cases_succ, laplacian_restore, material_restore, one_mul,
    restore, add_sub_cancel_left, sub_zero, neg_one_mul]
  have hd (s : Fin 3 → ℝ) : (∑ i, κ / H * (1 / H) * s i) = κ / H * (1 / H) * ∑ i, s i := by
    rw [Finset.mul_sum]
  rw [hd]
  refine and_congr ?_ (and_congr (forall_congr' fun j ↦ ?_) ?_)
  · simp [hκ.ne', hH.ne']
  · field_simp [hκ.ne', hH.ne', hν.ne', hρ.ne']
  · field_simp [hκ.ne', hH.ne', hT.ne']

end EarthScience.Boussinesq
