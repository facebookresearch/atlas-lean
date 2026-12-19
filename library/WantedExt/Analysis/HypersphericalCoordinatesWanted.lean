/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBall
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Determinant

@[expose] public section

namespace WantedExt.Analysis.HypersphericalCoordinatesWanted

open scoped BigOperators

/-- **Hyperspherical coordinate map.** For a natural number $m$, put $n=m+2$. Write
$p=(r,\theta_1,\ldots,\theta_{n-1})$. The map $\Phi\colon\mathbb{R}^n\to\mathbb{R}^n$
into Euclidean space has coordinates
$x_i=r(\prod_{j=1}^{i-1}\sin\theta_j)\cos\theta_i$ for $1\le i<n$, and
$x_n=r\prod_{j=1}^{n-1}\sin\theta_j$. An empty product is one.

Source: Juha Kinnunen, *Partial Differential Equations*, 2025, Chapter 7,
items 38–39, pp. 196–197,
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=199. -/
private noncomputable def hypersphericalMap (m : ℕ) (p : Fin (m + 2) → ℝ) :
    MathlibExt.Analysis.FunctionalAnalysis.RadialSobolevExteriorBallWanted.Rn (m + 2) :=
  (EuclideanSpace.equiv (Fin (m + 2)) ℝ).symm (fun i =>
    p 0 * (∏ j ∈ Finset.univ.filter
      (fun j : Fin (m + 2) => 0 < j.val ∧ j.val ≤ i.val), Real.sin (p j)) *
      (if i.val < m + 1 then Real.cos (p (i + 1)) else 1))

/-- **Local volume factor of hyperspherical coordinates.** For a natural number $m$, let
$n=m+2\ge2$ and $p=(r,\theta_1,\ldots,\theta_{n-1})$. Suppose $r>0$,
$0<\theta_j<\pi$ for $1\le j\le n-2$, and $0<\theta_{n-1}<2\pi$.
For the hyperspherical coordinate map $\Phi$, the absolute determinant of its coordinate
Jacobian, with variables ordered as $(r,\theta_1,\ldots,\theta_{n-1})$, is
$|\det D\Phi(p)|=r^{n-1}\prod_{j=1}^{n-2}(\sin\theta_j)^{n-1-j}$.
An empty product is one.

Source: Juha Kinnunen, *Partial Differential Equations*, 2025, Chapter 7,
items 38–39, pp. 196–197, which gives the factor as the change-of-variables
integrand without computing the determinant,
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=199 and
https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=200. -/
theorem_wanted abs_det_jacobianMatrix_hypersphericalMap
    (m : ℕ) (p : Fin (m + 2) → ℝ) (hr : 0 < p 0)
    (h_angles : ∀ j : Fin (m + 2), 0 < j.val → j.val < m + 1 →
      0 < p j ∧ p j < Real.pi)
    (h_last : 0 < p (Fin.last (m + 1)) ∧ p (Fin.last (m + 1)) < 2 * Real.pi) :
    |LinearMap.det (Matrix.toLin' (MetaMathlibExt.jacobianMatrix
      (fun q => EuclideanSpace.equiv (Fin (m + 2)) ℝ (hypersphericalMap m q)) p))| =
      (p 0) ^ (m + 1) * ∏ j ∈ Finset.univ.filter
        (fun j : Fin (m + 2) => 0 < j.val ∧ j.val < m + 1),
          (Real.sin (p j)) ^ (m + 1 - j.val)

end WantedExt.Analysis.HypersphericalCoordinatesWanted
