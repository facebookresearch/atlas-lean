/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimate
public import MathlibExt.Analysis.PDE.HarmonicDecay

/-!
# The Laplace equation in cylindrical coordinates

On a patch of cylindrical coordinates $(r,\theta,z)$ with $r>0$, the Cartesian Laplace equation
$u_{xx}+u_{yy}+u_{zz}=0$ for a $C^2$ function $u$ on an open subset of $\mathbb R^3$ is the
equation $v_{rr}+r^{-1}v_r+r^{-2}v_{\theta\theta}+v_{zz}=0$ for
$v(r,\theta,z)=u(r\cos\theta,r\sin\theta,z)$.
-/

@[expose] public section

namespace WantedExt.Analysis.PotentialTheory

open MathlibExt.Analysis.AMR22Problem3027Wanted (IsHarmonicOn)
open MathlibExt.Analysis.Fourier.HalfSpaceLaplaceDecayEstimateWanted (R3)
open MetaMathlibExt (partialDeriv)

/-- **Harmonic equation in cylindrical coordinates.** Let $\Omega\subseteq\mathbb R^3$ be open
and let $u:\mathbb R^3\to\mathbb R$ be $C^2$ on $\Omega$. Write points of the coordinate space
$\mathbb R^3$ as $(r,\theta,z)$, let $\Phi(r,\theta,z)=(r\cos\theta,\,r\sin\theta,\,z)$ and
$v=u\circ\Phi$. Let $U$ be an open coordinate patch on which $r>0$, with
$\Phi(U)\subseteq\Omega$. Then $u$ is harmonic on $\Phi(U)$ ($C^2$ there, with
$u_{xx}+u_{yy}+u_{zz}=0$ at every point of $\Phi(U)$) if and only if
$$v_{rr}+\frac1r v_r+\frac1{r^2}v_{\theta\theta}+v_{zz}=0$$
at every point of $U$.

Here $u_{xx}+u_{yy}+u_{zz}$ is the sum of the second iterated Fréchet derivative of $u$ on the
standard basis vectors, and the derivatives of $v$ are partial derivatives along the coordinate
axes $r$, $\theta$ and $z$. The angle $\theta$ ranges over all real numbers. The patch $U$ is
taken open; the equivalence holds point by point, so this openness is not needed.

Source: [J. Kinnunen, *Partial Differential Equations* (§4.14, cylindrical coordinates,
pp. 140–142)][kinnunen2025pde]. -/
theorem_wanted isHarmonicOn_image_iff_cylindrical
    (Ω : Set R3) (hΩ : IsOpen Ω) (u : R3 → ℝ) (hu : ContDiffOn ℝ 2 u Ω)
    (U : Set (Fin 3 → ℝ)) (_hU : IsOpen U) (hr : ∀ q ∈ U, 0 < q 0) :
    let Φ : (Fin 3 → ℝ) → R3 := fun q =>
      !₂[q 0 * Real.cos (q 1), q 0 * Real.sin (q 1), q 2]
    let v : (Fin 3 → ℝ) → ℝ := fun q => u (Φ q)
    Set.MapsTo Φ U Ω →
      (IsHarmonicOn (Φ '' U) u ↔
        ∀ q ∈ U,
          partialDeriv (partialDeriv v 0) 0 q + (q 0)⁻¹ * partialDeriv v 0 q +
            (q 0 ^ 2)⁻¹ * partialDeriv (partialDeriv v 1) 1 q +
            partialDeriv (partialDeriv v 2) 2 q = 0)

end WantedExt.Analysis.PotentialTheory
