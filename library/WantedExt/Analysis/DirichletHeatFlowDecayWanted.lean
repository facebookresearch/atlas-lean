/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Topology.Bornology.Basic
public import Mathlib.Topology.Sets.Opens
public import MathlibExt.Analysis.InnerProductSpace.DirichletSpectrum

@[expose] public section

open MeasureTheory Topology InnerProductSpace TopologicalSpace
open scoped ContDiff Laplacian

namespace WantedExt.Analysis.DirichletHeatFlowDecayWanted

/-- **Decay of Dirichlet heat flow at the first eigenvalue.** Let $\Omega\subset\mathbb{R}^n$ be a
nonempty bounded open set with smooth boundary, let $0<\lambda_1\le\lambda_2\le\cdots$ be the
Dirichlet eigenvalues of $-\Delta$ on $\Omega$, and let $(w_j)$ be a real orthonormal basis of
$L^2(\Omega)$ of Dirichlet eigenfunctions: each $w_j$ is smooth, vanishes on the boundary
$\partial\Omega$, satisfies $-\Delta w_j=\lambda_j w_j$ in $\Omega$, and its $L^2$ class is the
$j$-th basis vector. For real initial data $g\in L^2(\Omega)$, suppose the heat evolution with
zero boundary values is represented at positive time by
$u(\cdot,t)=\sum_j e^{-\lambda_j t}\langle g,w_j\rangle w_j$. Then, for every $t>0$,
$\|u(\cdot,t)\|\le e^{-\lambda_1 t}\|g\|$, and $u(\cdot,t)\to 0$ in $L^2(\Omega)$ as $t\to\infty$.

Eigenvalues are indexed from $0$, so the $0$-th eigenvalue is the $\lambda_1$ above. The smooth
boundary is given by a defining function.

Source: Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, §5.4, homogeneous
boundary problem, pp. 154–155, Dirichlet eigenbasis and (5.12), pp. 156–157, and Remark 5.13,
pp. 157–158 (https://math.aalto.fi/~jkkinnun/files/pde.pdf). -/
public theorem_wanted dirichlet_heat_flow_decay
    {n : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin n)))
    (hΩne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hΩbdd : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hΩsmooth : ∃ ρ : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ ∞ ρ ∧
      (Ω : Set (EuclideanSpace ℝ (Fin n))) = {x | ρ x < 0} ∧
      ∀ x, ρ x = 0 → fderiv ℝ ρ x ≠ 0)
    (S : NonnegativeDiscreteSpectrum) (hS : S.IsDirichletSpectrum Ω)
    (hS0pos : 0 < S 0)
    (b : HilbertBasis ℕ ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (w : ℕ → EuclideanSpace ℝ (Fin n) → ℝ)
    (hw_smooth : ∀ j, ContDiff ℝ ∞ (w j))
    (hw_bdry : ∀ j, ∀ x ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin n))), w j x = 0)
    (hw_eig : ∀ j, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      -(Δ (w j) x) = S j * w j x)
    (hw_rep : ∀ j, (b j : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] w j)
    (g : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (u : ℝ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hurep : ∀ t : ℝ, 0 < t →
      u t = ∑' j : ℕ, (Real.exp (-(S j) * t) * ⟪b j, g⟫_ℝ) • b j) :
    (∀ t : ℝ, 0 < t → ‖u t‖ ≤ Real.exp (-(S 0) * t) * ‖g‖) ∧
    Filter.Tendsto u Filter.atTop (nhds 0)

end WantedExt.Analysis.DirichletHeatFlowDecayWanted
