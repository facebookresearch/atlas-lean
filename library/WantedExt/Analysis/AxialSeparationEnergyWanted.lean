/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

namespace WantedExt.Analysis.AxialSeparationEnergyWanted

open Set Laplacian

/-- **Axial separation energy in the Dirichlet cylinder.** Let $a,b>0$ and
$\omega\in\mathbb R$. On the solid cylinder $\Omega=\{(x,y,z):x^2+y^2<a^2,
0<z<b\}$, let $u(x,y,z)=Z(z)V(x,y)$ be a real product that is nonzero at some
interior point, twice continuously differentiable in interior Cartesian coordinates,
and continuous on $\overline\Omega$. Suppose $-\Delta u=\omega^2u$ on $\Omega$,
with $u=0$ on both caps and on the side, including their rims.

There are real numbers $\beta,\lambda,c$ and an integer $m\ge1$, with $c\ne0$,
such that $\beta=(\pi m/b)^2$, $\lambda=\omega^2-\beta$,
$-Z''=\beta Z$ on $(0,b)$, $Z(0)=Z(b)=0$, and
$Z(z)=c\sin(\pi m z/b)$ for every $z\in[0,b]$.
The transverse factor satisfies $-\Delta V=\lambda V$ on the open disk
$x^2+y^2<a^2$ and vanishes on its boundary circle.

Writing $v(r,\theta)=V(r\cos\theta,r\sin\theta)$, the function $v(r,\cdot)$
is $2\pi$-periodic for $0\le r\le a$, and $v(a,\theta)=0$ for every real
$\theta$. For $0<r<a$ and every real $\theta$, the polar equation is
$-(v_{rr}+r^{-1}v_r+r^{-2}v_{\theta\theta})=\lambda v$.

Source: Victor Ivrii, [Partial Differential Equations]
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=285),
University of Toronto APM346, snapshot of 7 June 2021, §8.2.2,
(8.2.7)–(8.2.9) and the separation immediately below them, p. 275;
Proposition 4.1.1, (4.1.9)–(4.1.10), p. 129. Ivrii separates the variables
formally; the regularity, continuity and nonvanishing hypotheses and the pointwise
conclusions on the boundary and at the axis are this formalization's. -/
theorem_wanted axial_separation_energy
    (a b ω : ℝ) (Z : ℝ → ℝ) (V : EuclideanSpace ℝ (Fin 2) → ℝ) :
    let horizontal := fun p : EuclideanSpace ℝ (Fin 3) =>
      (WithLp.toLp 2 ![p 0, p 1] : EuclideanSpace ℝ (Fin 2))
    let point := fun (q : EuclideanSpace ℝ (Fin 2)) (z : ℝ) =>
      (WithLp.toLp 2 ![q 0, q 1, z] : EuclideanSpace ℝ (Fin 3))
    let Ω := {p : EuclideanSpace ℝ (Fin 3) | ‖horizontal p‖ < a ∧ p 2 ∈ Ioo 0 b}
    let C := {p : EuclideanSpace ℝ (Fin 3) | ‖horizontal p‖ ≤ a ∧ p 2 ∈ Icc 0 b}
    let u := fun p : EuclideanSpace ℝ (Fin 3) => Z (p 2) * V (horizontal p)
    let v := fun r θ : ℝ => V (WithLp.toLp 2 ![r * Real.cos θ, r * Real.sin θ])
    ∀ (ha : 0 < a) (hb : 0 < b)
      (hC2 : ContDiffOn ℝ 2 u Ω) (hcontinuous : ContinuousOn u C)
      (hnonzero : ∃ p ∈ Ω, u p ≠ 0)
      (hHelmholtz : ∀ p ∈ Ω, -(Δ u) p = ω ^ 2 * u p)
      (hcaps : ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ ≤ a →
        u (point q 0) = 0 ∧ u (point q b) = 0)
      (hside : ∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ = a →
        ∀ z ∈ Icc 0 b, u (point q z) = 0),
      ∃ (β lam c : ℝ) (m : ℕ),
        0 < m ∧ c ≠ 0 ∧
        β = (Real.pi * (m : ℝ) / b) ^ 2 ∧ lam = ω ^ 2 - β ∧
        (∀ z ∈ Ioo 0 b, -deriv (deriv Z) z = β * Z z) ∧
        Z 0 = 0 ∧ Z b = 0 ∧
        (∀ z ∈ Icc 0 b, Z z = c * Real.sin (Real.pi * (m : ℝ) * z / b)) ∧
        (∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ < a → -(Δ V) q = lam * V q) ∧
        (∀ q : EuclideanSpace ℝ (Fin 2), ‖q‖ = a → V q = 0) ∧
        (∀ r ∈ Icc 0 a, Function.Periodic (v r) (2 * Real.pi)) ∧
        (∀ θ : ℝ, v a θ = 0) ∧
        (∀ r ∈ Ioo 0 a, ∀ θ : ℝ,
          -(deriv (deriv (fun s : ℝ => v s θ)) r +
            r⁻¹ * deriv (fun s : ℝ => v s θ) r +
            (r ^ 2)⁻¹ * deriv (deriv (v r)) θ) = lam * v r θ)

end WantedExt.Analysis.AxialSeparationEnergyWanted
