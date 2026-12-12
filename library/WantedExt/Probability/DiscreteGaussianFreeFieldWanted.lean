/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace WantedExt.Probability.DiscreteGaussianFreeField

/-- For a vertex type `V` and finite boundary `B`, the interior consists of the vertices
of `V` outside `B`: coordinates of a field with prescribed zero boundary values. -/
public abbrev Interior {V : Type*} [DecidableEq V] (boundary : Finset V) :=
  {x : V // x ∉ boundary}

private def zeroExtension {V : Type*} [DecidableEq V] (boundary : Finset V)
    (h : Interior boundary → ℝ) : V → ℝ :=
  fun x => if hx : x ∉ boundary then h ⟨x, hx⟩ else 0

private def edgeWeight {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (c : V → V → ℝ) (x y : V) : ℝ :=
  if G.Adj x y then c x y else 0

private noncomputable def laplacian {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, edgeWeight G c x y * (f y - f x)

private noncomputable def energy {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (c : V → V → ℝ) (f : V → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x, ∑ y, edgeWeight G c x y * (f x - f y) ^ 2

private noncomputable def weightedLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun x => ∑ y, edgeWeight G c x y) - Matrix.of (edgeWeight G c)

private noncomputable def dirichletLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → ℝ) (boundary : Finset V) :
    Matrix (Interior boundary) (Interior boundary) ℝ :=
  (weightedLaplacian G c).submatrix Subtype.val Subtype.val

/-- On a finite connected simple graph with symmetric positive edge conductances and a
nonempty proper boundary, the zero-boundary Dirichlet energy agrees with the quadratic
form of the negative Laplacian. Its principal interior matrix is symmetric and strictly
positive definite. There is a centered Gaussian probability law on the interior coordinates
with Lebesgue density `a * exp (-energy / 2)` for a positive normalizing constant `a`.
Extending its samples by zero gives a centered Gaussian field vanishing on the boundary.

In the sum over all pairs, the edge conductances are extended by zero off the edges, so
conductances away from edges are ignored. The Dirichlet matrix is the principal block of the
full weighted Laplacian, so its diagonal includes conductances incident to the boundary.
Lebesgue measure is the finite product measure on the interior coordinate space.

Sources: S. Sheffield, *Gaussian free fields for mathematicians*, Probab. Theory Related
Fields 139 (2007), 521–541, §4.1, https://doi.org/10.1007/s00440-006-0050-1;
N. Berestycki and E. Powell, *Gaussian Free Field and Liouville Quantum Gravity*,
https://doi.org/10.1017/9781009405492, with numbering from arXiv:2404.16642v2,
Chapter 1, §1.1, Definition 1.5 and Theorem 1.8. -/
public theorem_wanted discreteGaussianFreeField {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconnected : G.Connected)
    (c : V → V → ℝ) (hsymm : ∀ x y, G.Adj x y → c x y = c y x)
    (hpos : ∀ x y, G.Adj x y → 0 < c x y) (boundary : Finset V)
    (hboundary : boundary.Nonempty) (hproper : boundary ≠ Finset.univ) :
    (∀ f : V → ℝ, (∀ x ∈ boundary, f x = 0) →
      energy G c f = ∑ x : Interior boundary, f x * (-laplacian G c f x)) ∧
    (∀ h : Interior boundary → ℝ,
      dirichletLaplacian G c boundary *ᵥ h =
        fun x : Interior boundary => -laplacian G c (zeroExtension boundary h) x) ∧
    (dirichletLaplacian G c boundary).IsSymm ∧
    (dirichletLaplacian G c boundary).PosDef ∧
    ∃ μ : Measure (Interior boundary → ℝ),
      IsProbabilityMeasure μ ∧ IsGaussian μ ∧ Integrable id μ ∧
      (∫ h, h ∂μ) = 0 ∧
      HasGaussianLaw (zeroExtension boundary) μ ∧
      Integrable (zeroExtension boundary) μ ∧
      (∫ h, zeroExtension boundary h ∂μ) = 0 ∧
      (∀ h : Interior boundary → ℝ, ∀ x ∈ boundary, zeroExtension boundary h x = 0) ∧
      ∃ a : ℝ, 0 < a ∧
        μ = volume.withDensity (fun h =>
          ENNReal.ofReal (a * Real.exp (-energy G c (zeroExtension boundary h) / 2)))

end WantedExt.Probability.DiscreteGaussianFreeField
