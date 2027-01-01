/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Probability.Diffusion.FokkerPlanckGradient
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Bornology.Basic

/-! # Stationary action for a displacement field with gradient and divergence terms -/

open Set
open scoped ContDiff
open MetaMathlibExt
open MathlibExt.Probability.FokkerPlanck

namespace WantedExt.Physics.DisplacementFieldActionWanted

/-- **Stationary action and equations of motion for a displacement field.** Let $t_0 < t_1$ be
real times, $\Omega \subset \mathbb{R}^3$ a bounded open set, and $U = (t_0, t_1) \times \Omega$
the spacetime region. Let $\rho$, $a$, $b$ be real constants, $u$ a smooth displacement field
on $U$ with values in $\mathbb{R}^3$, and $f$ a smooth vector load. Write $u_t$ for the time
derivative, $Du$ for the spatial Jacobian matrix with entries $\partial_j u_i$, and
$|Du|^2 = \sum_{i,j}(\partial_j u_i)^2$ for its full squared norm. The action density is
$\mathcal{L} = \frac12\rho|u_t|^2 - \frac12 a|Du|^2 - \frac12 b(\mathrm{div}\,u)^2 + f\cdot u$.
A field is stationary when, for every smooth variation supported in $U$, the action
$s \mapsto \int (\mathcal{L}(u + sv) - \mathcal{L}(u))$ has derivative zero at $s = 0$.
Then stationarity holds if and only if $u$ satisfies, at every point of $U$,
$\rho u_{tt} = a\Delta u + b\nabla(\mathrm{div}\,u) + f$, with $\Delta$ acting componentwise
as the divergence of the gradient. The momentum density is $\pi = \rho u_t$, and the Hamiltonian
density $\pi \cdot u_t - \mathcal{L}$ equals
$\frac12\rho|u_t|^2 + \frac12 a|Du|^2 + \frac12 b(\mathrm{div}\,u)^2 - f\cdot u$ at every point
of $U$. The condition $t_0<t_1$ is the source's setting; the statement does not use it.

Source: Victor Ivrii, Partial Differential Equations, §10.5.2, (10.5.19)–(10.5.22), p. 320, and
Example 10.5.4, (10.5.30)–(10.5.32), p. 321; the ordered sum of squared spatial derivatives is
specified again in §14.1.2, Example 14.1.2, (14.1.14)–(14.1.15), pp. 395–396.
https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=331 -/
public theorem_wanted displacementFieldAction_equations
    (t₀ t₁ : ℝ) (_ht : t₀ < t₁)
    (Ω : Set (Fin 3 → ℝ)) (hΩ : IsOpen Ω) (hΩB : Bornology.IsBounded Ω)
    (ρ a b : ℝ)
    (u f : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ)
    (hu : ContDiffOn ℝ ∞ u (Ioo t₀ t₁ ×ˢ Ω))
    (hf : ContDiffOn ℝ ∞ f (Ioo t₀ t₁ ×ˢ Ω)) :
    let U := Ioo t₀ t₁ ×ˢ Ω
    let timeDeriv := fun (w : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) (i : Fin 3) =>
      deriv (fun s : ℝ => w (s, p.2) i) p.1
    let gradSq := fun (w : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) =>
      ∑ i, ∑ j, (jacobianMatrix (fun y => w (p.1, y)) p.2 i j) ^ 2
    let divField := fun (w : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) =>
      divergence (fun y => w (p.1, y)) p.2
    let density := fun (w : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ) (p : ℝ × (Fin 3 → ℝ)) =>
      (ρ / 2) * (∑ i, (timeDeriv w p i) ^ 2)
        - (a / 2) * gradSq w p - (b / 2) * (divField w p) ^ 2
        + ∑ i, f p i * w p i
    let stationary : Prop :=
      ∀ v : ℝ × (Fin 3 → ℝ) → Fin 3 → ℝ, ContDiff ℝ ∞ v → tsupport v ⊆ U →
        HasDerivAt (fun s : ℝ => ∫ p, (density (fun q => u q + s • v q) p - density u p)) 0 0
    let fieldEq : Prop :=
      ∀ p ∈ U, ∀ i : Fin 3,
        ρ * iteratedDeriv 2 (fun s : ℝ => u (s, p.2) i) p.1
          = a * divergence (grad (fun y => u (p.1, y) i)) p.2
            + b * grad (fun y => divergence (fun z => u (p.1, z)) y) p.2 i
            + f p i
    let momentum := fun (p : ℝ × (Fin 3 → ℝ)) => ρ • timeDeriv u p
    (stationary ↔ fieldEq) ∧
      ∀ p ∈ U, (∑ i, momentum p i * timeDeriv u p i) - density u p
        = (ρ / 2) * (∑ i, (timeDeriv u p i) ^ 2)
          + (a / 2) * gradSq u p + (b / 2) * (divField u p) ^ 2
          - ∑ i, f p i * u p i

end WantedExt.Physics.DisplacementFieldActionWanted
