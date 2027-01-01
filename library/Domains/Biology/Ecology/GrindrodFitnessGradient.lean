/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Physlib.Mathematics.Calculus.Divergence
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! # Grindrod's two-species fitness-gradient dispersal model

Two species with densities `u₁, u₂` on a bounded planar domain `Ω` grow at the rate of their
fecundities `Eᵢ`, diffuse, and are advected with velocities `wᵢ = ∇φᵢ` that follow the gradients
of smoothed fecundities `φᵢ`, solving `-εᵢ Δφᵢ + φᵢ = Eᵢ`, with homogeneous Neumann conditions on
the boundary (Kurowski, Krause, Mizuguchi, Grindrod and Van Gorder, 2017, Eqs. (5)–(9) and (11)).

## Main results

* `grindrodFitnessGradientDispersal`: for classical solutions of the model, the smoothing
  relation for positive `εᵢ`; for `εᵢ = 0`, `φᵢ = Eᵢ` and the velocity is the gradient of the
  fecundity; the transport flux `δᵢ ∇uᵢ - uᵢ wᵢ` has zero normal component on the boundary;
  under the stated integrability and Gauss–Green hypotheses, only the reaction term changes the
  total population `∫_Ω uᵢ`; and the classification of the three interaction types.

## Implementation notes

The definitions keep the names, the namespace and the docstrings they had as wanted statements,
and the statement of `grindrodFitnessGradientDispersal` is unchanged. The proof is derived here.
The normal component of the flux vanishes on the boundary because `wᵢ = ∇φᵢ` on the closure of
`Ω` and both normal derivatives vanish. For `εᵢ = 0`, `φᵢ = Eᵢ` on the open set `Ω`, so the two
functions have the same gradient. For the balance law, the time derivative of `∫_Ω uᵢ` is the
integral of the right-hand side of the model equation; the divergence of the flux is
`δᵢ Δuᵢ - ∇ · (uᵢ wᵢ)`, as the divergence of the gradient of a twice differentiable function is
its Laplacian (derived here in an orthonormal basis), so the Gauss–Green identity and the zero
normal flux on the boundary make the diffusion and transport terms integrate to zero. Some
hypotheses of the statement, the outward normal, the admissibility of the parameters and the
nonnegativity of the densities, belong to the model and are not used by the proof.

## References

* L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod and R. A. Van Gorder, "Two-species
  migration and clustering in two-dimensional domains", Bulletin of Mathematical Biology 79
  (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0: the model, Eqs. (5)–(8)
  (p. 2305); the fecundities, Eq. (9), and the limit `ε = 0`, `φᵢ = Eᵢ`, `wᵢ = ∇Eᵢ` (p. 2306);
  the Neumann conditions (11), the no-flux identity (12) and the three interaction types (§3,
  p. 2307).
-/

@[expose] public section

namespace WantedExt.Biology.GrindrodFitnessGradientWanted

open MeasureTheory
open scoped Topology InnerProductSpace

/-- The ambient space of the model, the Euclidean plane $\mathbb{R}^2$. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Parameters of the model for species $i$ (index `0` is species 1, index `1` is species 2):
$r_i$, $\delta_i$, $\varepsilon_i$, the resource $A_i(x)$, the hazard $d_i(x)$, and the
coefficients $a_i$ of $u_1$ and $b_i$ of $u_2$ in the fecundity. -/
structure Parameters where
  /-- The coefficient $r_i$ of each species' growth term $r_i u_i E_i$. -/
  r : Fin 2 → ℝ
  /-- The diffusion coefficient $\delta_i$ of each species. -/
  δ : Fin 2 → ℝ
  /-- The smoothing coefficient $\varepsilon_i$ of each species' fecundity. -/
  ε : Fin 2 → ℝ
  /-- The resource $A_i(x)$ of each species at each point. -/
  A : Fin 2 → Plane → ℝ
  /-- The hazard $d_i(x)$ of each species at each point. -/
  d : Fin 2 → Plane → ℝ
  /-- The coefficient $a_i$ of $u_1$ in each species' fecundity. -/
  a : Fin 2 → ℝ
  /-- The coefficient $b_i$ of $u_2$ in each species' fecundity. -/
  b : Fin 2 → ℝ

/-- For each $i$: $r_i \ge 0$, $0 < \delta_i < 1$, $\varepsilon_i \ge 0$, and $A_i(x) \ge 0$,
$d_i(x) \ge 0$ on $\Omega$; $a_1 > 0$ and $b_2 > 0$; $a_2$ and $b_1$ are unrestricted. -/
def AdmissibleParameters (Ω : Set Plane) (p : Parameters) : Prop :=
  (∀ i, 0 ≤ p.r i ∧ 0 < p.δ i ∧ p.δ i < 1 ∧ 0 ≤ p.ε i) ∧
  (∀ i x, x ∈ Ω → 0 ≤ p.A i x ∧ 0 ≤ p.d i x) ∧
  0 < p.a 0 ∧ 0 < p.b 1

/-- $E_i(t, x) = A_i(x) - a_i u_1(t, x) - b_i u_2(t, x) - d_i(x)$, the projected net rate of
reproduction of species $i$. -/
def fecundity (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (i : Fin 2) (t : ℝ) (x : Plane) : ℝ :=
  p.A i x - p.a i * u 0 t x - p.b i * u 1 t x - p.d i x

/-- A local regular defining function gives the outward unit normal on a $C^1$ boundary. -/
def HasOutwardNormal (Ω : Set Plane) (n : Plane → Plane) : Prop :=
  ∀ x ∈ frontier Ω, ∃ ρ : Plane → ℝ,
    ContDiffAt ℝ 1 ρ x ∧ ρ x = 0 ∧ gradient ρ x ≠ 0 ∧
    (∀ᶠ y in 𝓝 x, y ∈ Ω ↔ ρ y < 0) ∧
    n x = ‖gradient ρ x‖⁻¹ • gradient ρ x

/-- The flux vector $\delta_i \nabla u_i - u_i w_i$ of species $i$, with the sign used in the
no-flux condition. -/
noncomputable def flux (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (w : Fin 2 → ℝ → Plane → Plane) (i : Fin 2) (t : ℝ) (x : Plane) : Plane :=
  p.δ i • gradient (u i t) x - u i t x • w i t x

/-- Explicit analytic hypotheses for population balance: integrability on $\Omega$ of $u_i$,
$r_i u_i E_i$, $\Delta u_i$ and $\nabla \cdot (u_i w_i)$, differentiation under the integral,
and the Gauss–Green identity for the transport flux. The measure `σ` is the
boundary measure in that identity. -/
def BalanceHypotheses (Ω : Set Plane) (n : Plane → Plane) (σ : Measure Plane)
    (p : Parameters) (u : Fin 2 → ℝ → Plane → ℝ)
    (w : Fin 2 → ℝ → Plane → Plane) (i : Fin 2) (t : ℝ) : Prop :=
  IntegrableOn (u i t) Ω ∧
  IntegrableOn (fun x => p.r i * u i t x * fecundity p u i t x) Ω ∧
  IntegrableOn (Laplacian.laplacian (u i t)) Ω ∧
  IntegrableOn (divergence ℝ (fun x => u i t x • w i t x)) Ω ∧
  HasDerivAt (fun s => ∫ x in Ω, u i s x)
    (∫ x in Ω, deriv (fun s => u i s x) t) t ∧
  (∫ x in Ω, divergence ℝ (flux p u w i t) x) =
    ∫ x in frontier Ω, ⟪n x, flux p u w i t x⟫_ℝ ∂σ

/-- The three interaction types: competition, intraguild (generalist) predation, and
predator–prey. -/
inductive InteractionType
  | competition
  | intraguildPredation
  | predatorPrey

/-- $A_1 > 0$ on $\Omega$ and $a_1, b_1, b_2 > 0$, and: competition, $A_2 > 0$ on $\Omega$ and
$a_2 > 0$; intraguild predation, $A_2 > 0$ on $\Omega$ and $a_2 < 0$; predator–prey, $A_2 = 0$ on
$\Omega$ and $a_2 < 0$. -/
def HasInteractionType (Ω : Set Plane) (p : Parameters) (k : InteractionType) : Prop :=
  (∀ x ∈ Ω, 0 < p.A 0 x) ∧ 0 < p.a 0 ∧ 0 < p.b 0 ∧ 0 < p.b 1 ∧
  match k with
  | .competition => (∀ x ∈ Ω, 0 < p.A 1 x) ∧ 0 < p.a 1
  | .intraguildPredation => (∀ x ∈ Ω, 0 < p.A 1 x) ∧ p.a 1 < 0
  | .predatorPrey => (∀ x ∈ Ω, p.A 1 x = 0) ∧ p.a 1 < 0

section Proof

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

-- The gradient of a real function, written in an orthonormal basis.
private theorem gradient_eq_sum {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (f : E → ℝ) : gradient f = fun y => ∑ j, fderiv ℝ f y (b j) • b j := by
  funext y
  conv_lhs => rw [← b.sum_repr' (gradient f y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_comm, inner_gradient_left]

-- The gradient of a twice differentiable function is differentiable.
private theorem differentiableAt_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    DifferentiableAt ℝ (gradient f) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  rw [gradient_eq_sum (stdOrthonormalBasis ℝ E) f]
  exact DifferentiableAt.fun_sum fun j _ =>
    (hdf.clm_apply (differentiableAt_const _)).smul_const _

-- The divergence of the gradient of a twice differentiable function is its Laplacian.
private theorem divergence_gradient {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ 2 f x) :
    divergence ℝ (gradient f) x = Laplacian.laplacian f x := by
  set b := stdOrthonormalBasis ℝ E
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg := differentiableAt_gradient hf
  rw [divergence_eq_sum_fderiv' b.toBasis,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f b]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [b.coe_toBasis_repr_apply, b.repr_apply_apply, iteratedFDeriv_two_apply]
  have h1 : ⟪b i, fderiv ℝ (gradient f) x (b.toBasis i)⟫_ℝ =
      fderiv ℝ (fun y => ⟪b i, gradient f y⟫_ℝ) x (b i) := by
    rw [fderiv_inner_apply ℝ (differentiableAt_const _) hg, fderiv_const_apply,
      zero_apply, inner_zero_left, add_zero, b.coe_toBasis]
  have h2 : (fun y => ⟪b i, gradient f y⟫_ℝ) = fun y => fderiv ℝ f y (b i) := by
    funext y
    rw [real_inner_comm, inner_gradient_left]
  rw [h1, h2, fderiv_clm_apply hdf (differentiableAt_const _)]
  simp

end Proof

-- The outward normal `hn`, the admissibility of the parameters `hp` and the nonnegativity of the
-- densities `hu` belong to the model and are not used by the proof.
set_option linter.unusedVariables false in
/-- Classical formulation of Grindrod's two-species fitness-gradient dispersal model and its
refinements.

Let $\Omega \subset \mathbb{R}^2$ be a bounded, open, connected, nonempty domain with $C^1$
boundary and outward unit normal $n$: near each boundary point $x$, $\Omega = \{\rho < 0\}$ for
a function $\rho$ that is $C^1$ near $x$, with $\rho(x) = 0$, $\nabla \rho(x) \neq 0$ and
$n(x) = \nabla \rho(x) / |\nabla \rho(x)|$. For species $i = 1, 2$, let $u_i(t, x)$ be the
density, $\varphi_i(t, x)$ the potential and $w_i(t, x)$ the velocity; let $r_i \ge 0$,
$0 < \delta_i < 1$ and $\varepsilon_i \ge 0$; let $A_i(x) \ge 0$ and $d_i(x) \ge 0$ on $\Omega$;
and let $a_1 > 0$ and $b_2 > 0$, with $a_2$ and $b_1$ unrestricted. The fecundity of species
$i$ is $E_i = A_i(x) - a_i u_1 - b_i u_2 - d_i(x)$ and its flux is
$J_i = \delta_i \nabla u_i - u_i w_i$.

Assume that, for every $t > 0$: $u_i(t, \cdot) \ge 0$ on $\overline{\Omega}$; $u_i(t, \cdot)$
and $\varphi_i(t, \cdot)$ are $C^2$ near every point of $\overline{\Omega}$; the velocity
$w_i$ is the gradient $\nabla \varphi_i$ on $\overline{\Omega}$;
$\partial_t u_i = r_i u_i E_i + \delta_i \Delta u_i - \nabla \cdot (u_i w_i)$ and
$-\varepsilon_i \Delta \varphi_i + \varphi_i = E_i$ in $\Omega$; and $n \cdot \nabla u_i = 0$ and
$n \cdot \nabla \varphi_i = 0$ on $\partial \Omega$. Then, for every $t > 0$ and $i = 1, 2$:

1. if $\varepsilon_i > 0$, then $-\varepsilon_i \Delta \varphi_i + \varphi_i = E_i$ in $\Omega$;
2. if $\varepsilon_i = 0$, then $\varphi_i = E_i$ in $\Omega$, and the velocity is the fecundity
   gradient: $E_i(t, \cdot)$ is differentiable in $\Omega$, with $\nabla E_i = w_i$;
3. the flux has zero normal component on the boundary: $n \cdot J_i = 0$ on $\partial \Omega$;
4. if, for a measure $\sigma$ on $\mathbb{R}^2$, the functions $u_i$, $r_i u_i E_i$,
   $\Delta u_i$ and $\nabla \cdot (u_i w_i)$ at time $t$ are integrable on $\Omega$,
   $\frac{d}{dt} \int_\Omega u_i = \int_\Omega \partial_t u_i$ at $t$, and
   $\int_\Omega \nabla \cdot J_i = \int_{\partial \Omega} n \cdot J_i \, d\sigma$, then
   $\frac{d}{dt} \int_\Omega u_i = \int_\Omega r_i u_i E_i$ at $t$;
5. if $A_1 > 0$ on $\Omega$ and $a_1, b_1, b_2 > 0$, the interaction is competition exactly
   when $A_2 > 0$ on $\Omega$ and $a_2 > 0$, intraguild (generalist) predation exactly when
   $A_2 > 0$ on $\Omega$ and $a_2 < 0$, and predator–prey exactly when $A_2 = 0$ on $\Omega$ and
   $a_2 < 0$.

The statement assumes the model equations and asserts their refinements; it asserts neither
existence nor uniqueness of solutions.

Source: L. Kurowski, A. L. Krause, H. Mizuguchi, P. Grindrod, and R. A. Van Gorder,
"Two-species migration and clustering in two-dimensional domains", Bulletin of Mathematical
Biology 79 (2017), 2302–2333, https://doi.org/10.1007/s11538-017-0331-0 (not read; unverified): the
model, Eqs. (5)–(8) (p. 2305); the fecundities, Eq. (9), and the case $\varepsilon_i = 0$ (p. 2306);
the Neumann
conditions (11), the no-flux identity (12) and the three interaction types (§3, stated there for
spatially constant resources (not read; unverified)), p. 2307. Item 4 (population balance) is
derived here and is not a result of the source (not read; unverified); the $C^1$ boundary and the
$C^2$ regularity are this statement's own
conventions. -/
theorem grindrodFitnessGradientDispersal
    (Ω : Set Plane) (n : Plane → Plane) (p : Parameters)
    (u φ : Fin 2 → ℝ → Plane → ℝ) (w : Fin 2 → ℝ → Plane → Plane)
    (hΩ : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω)
    (hn : HasOutwardNormal Ω n)
    (hp : AdmissibleParameters Ω p)
    (hu : ∀ i t x, 0 < t → x ∈ closure Ω → 0 ≤ u i t x)
    (hregularity : ∀ i t x, 0 < t → x ∈ closure Ω →
      ContDiffAt ℝ 2 (u i t) x ∧ ContDiffAt ℝ 2 (φ i t) x)
    (hvelocity : ∀ i t x, 0 < t → x ∈ closure Ω →
      HasGradientAt (φ i t) (w i t x) x)
    (hpopulation : ∀ i t x, 0 < t → x ∈ Ω →
      HasDerivAt (fun s => u i s x)
        (p.r i * u i t x * fecundity p u i t x +
          p.δ i * Laplacian.laplacian (u i t) x -
          divergence ℝ (fun y => u i t y • w i t y) x) t)
    (hsmoothing : ∀ i t x, 0 < t → x ∈ Ω →
      -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x)
    (hneumann : ∀ i t x, 0 < t → x ∈ frontier Ω →
      ⟪n x, gradient (u i t) x⟫_ℝ = 0 ∧ ⟪n x, gradient (φ i t) x⟫_ℝ = 0) :
    (∀ i t x, 0 < t → x ∈ Ω → 0 < p.ε i →
      -p.ε i * Laplacian.laplacian (φ i t) x + φ i t x = fecundity p u i t x) ∧
    (∀ i t x, 0 < t → x ∈ Ω → p.ε i = 0 →
      φ i t x = fecundity p u i t x ∧
      HasGradientAt (fecundity p u i t) (w i t x) x ∧
      w i t x = gradient (fecundity p u i t) x) ∧
    (∀ i t x, 0 < t → x ∈ frontier Ω → ⟪n x, flux p u w i t x⟫_ℝ = 0) ∧
    (∀ (σ : Measure Plane) i t, 0 < t → BalanceHypotheses Ω n σ p u w i t →
      HasDerivAt (fun s => ∫ x in Ω, u i s x)
        (∫ x in Ω, p.r i * u i t x * fecundity p u i t x) t) ∧
    (((∀ x ∈ Ω, 0 < p.A 0 x) ∧ 0 < p.a 0 ∧ 0 < p.b 0 ∧ 0 < p.b 1) →
      (HasInteractionType Ω p .competition ↔
        (∀ x ∈ Ω, 0 < p.A 1 x) ∧ 0 < p.a 1) ∧
      (HasInteractionType Ω p .intraguildPredation ↔
        (∀ x ∈ Ω, 0 < p.A 1 x) ∧ p.a 1 < 0) ∧
      (HasInteractionType Ω p .predatorPrey ↔
        (∀ x ∈ Ω, p.A 1 x = 0) ∧ p.a 1 < 0)) := by
  have hΩo : IsOpen Ω := hΩ.1
  -- The transport flux has zero normal component on the boundary.
  have hflux0 : ∀ i t x, 0 < t → x ∈ frontier Ω → ⟪n x, flux p u w i t x⟫_ℝ = 0 := by
    intro i t x ht hx
    have hw : w i t x = gradient (φ i t) x :=
      (hvelocity i t x ht (frontier_subset_closure hx)).gradient.symm
    obtain ⟨h1, h2⟩ := hneumann i t x ht hx
    simp only [flux, inner_sub_right, real_inner_smul_right, hw, h1, h2, mul_zero, sub_zero]
  refine ⟨fun i t x ht hx _ => hsmoothing i t x ht hx, ?_, hflux0, ?_, ?_⟩
  · -- Without smoothing, the potential is the fecundity near every point of the open domain.
    intro i t x ht hx hε
    have hφE : ∀ y ∈ Ω, φ i t y = fecundity p u i t y := by
      intro y hy
      have h := hsmoothing i t y ht hy
      rwa [hε, neg_zero, zero_mul, zero_add] at h
    have heq : fecundity p u i t =ᶠ[𝓝 x] φ i t := by
      filter_upwards [hΩo.mem_nhds hx] with y hy using (hφE y hy).symm
    have hg : HasGradientAt (fecundity p u i t) (w i t x) x :=
      (hvelocity i t x ht (subset_closure hx)).congr_of_eventuallyEq heq
    exact ⟨hφE x hx, hg, hg.gradient.symm⟩
  · -- Population balance.
    intro σ i t ht hB
    obtain ⟨-, hint_r, hint_lap, hint_div, hderiv, hgauss⟩ := hB
    have hΩm : MeasurableSet Ω := hΩo.measurableSet
    have hdiv : ∀ x ∈ Ω, divergence ℝ (flux p u w i t) x =
        p.δ i * Laplacian.laplacian (u i t) x - divergence ℝ (fun y => u i t y • w i t y) x := by
      intro x hx
      obtain ⟨hu2, hφ2⟩ := hregularity i t x ht (subset_closure hx)
      have hgu := differentiableAt_gradient hu2
      have hw : DifferentiableAt ℝ (w i t) x := by
        have heq : w i t =ᶠ[𝓝 x] gradient (φ i t) := by
          filter_upwards [hΩo.mem_nhds hx] with y hy
          exact (hvelocity i t y ht (subset_closure hy)).gradient.symm
        exact (differentiableAt_gradient hφ2).congr_of_eventuallyEq heq
      have hud : DifferentiableAt ℝ (u i t) x := hu2.differentiableAt (by norm_num)
      have hd1 : DifferentiableAt ℝ (fun y => p.δ i • gradient (u i t) y) x := hgu.fun_const_smul _
      have hd2 : DifferentiableAt ℝ (fun y => u i t y • w i t y) x := hud.smul hw
      change divergence ℝ (fun y => p.δ i • gradient (u i t) y - u i t y • w i t y) x = _
      rw [divergence_sub hd1 hd2, divergence_const_smul hgu, divergence_gradient hu2]
    have hzero : ∫ x in Ω, (p.δ i * Laplacian.laplacian (u i t) x -
        divergence ℝ (fun y => u i t y • w i t y) x) = 0 := by
      rw [← setIntegral_congr_fun hΩm hdiv, hgauss]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx => hflux0 i t x ht hx
    have hpt : ∀ x ∈ Ω, deriv (fun s => u i s x) t =
        p.r i * u i t x * fecundity p u i t x + (p.δ i * Laplacian.laplacian (u i t) x -
          divergence ℝ (fun y => u i t y • w i t y) x) := by
      intro x hx
      rw [(hpopulation i t x ht hx).deriv]
      ring
    have hint2 : IntegrableOn (fun x => p.δ i * Laplacian.laplacian (u i t) x -
        divergence ℝ (fun y => u i t y • w i t y) x) Ω :=
      (Integrable.const_mul hint_lap (p.δ i)).sub hint_div
    have hI : ∫ x in Ω, deriv (fun s => u i s x) t =
        ∫ x in Ω, p.r i * u i t x * fecundity p u i t x := by
      rw [setIntegral_congr_fun hΩm hpt, integral_add hint_r hint2, hzero, add_zero]
    rw [← hI]
    exact hderiv
  · -- The interaction types.
    intro h
    refine ⟨⟨fun hk => hk.2.2.2.2, fun he => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he⟩⟩,
      ⟨fun hk => hk.2.2.2.2, fun he => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he⟩⟩,
      ⟨fun hk => hk.2.2.2.2, fun he => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2, he⟩⟩⟩

end WantedExt.Biology.GrindrodFitnessGradientWanted
