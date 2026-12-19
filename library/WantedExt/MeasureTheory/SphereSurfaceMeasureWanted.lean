/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Surface measure of the unit sphere as a cone measure

The sphere measure of Lebesgue measure on Euclidean space (Mathlib's cone measure) is the
surface measure of the unit sphere: it satisfies the parametrized hypersurface-integral identity
for every local parametrization, and the open-cone formula for every Borel subset of the sphere.
-/

public section

open MeasureTheory
open scoped ContDiff Pointwise

namespace WantedExt.MeasureTheory.SphereSurfaceMeasureWanted

-- Local parametrizations of the unit sphere: open domain, C^1, sphere-valued, homeomorphic onto an
-- open subset, injective derivative.
private def IsLocalParametrization (d : ℕ) (D : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (S : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsOpen D ∧
  ContDiffOn ℝ 1 S D ∧
  (∀ y ∈ D, S y ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∧
  ContinuousOn S D ∧ Set.InjOn S D ∧
  IsOpen {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    (u : EuclideanSpace ℝ (Fin d)) ∈ S '' D} ∧
  (∃ T : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin (d - 1)),
    ContinuousOn T (S '' D) ∧ ∀ y ∈ D, T (S y) = y) ∧
  (∀ y ∈ D, Function.Injective ⇑(fderiv ℝ S y))

-- The matrix of partial derivatives of `S` at `y` with `S y` as its last column.
private noncomputable def paramMatrix (d : ℕ)
    (S : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d))
    (y : EuclideanSpace ℝ (Fin (d - 1))) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j =>
    if h : j.val < d - 1 then (fderiv ℝ S y (EuclideanSpace.single ⟨j.val, h⟩ 1)) i
    else (S y) i

-- Surface measures of the unit sphere: the parametrized surface-integral identity for every local
-- parametrization and Borel set.
private noncomputable def IsSurfaceMeasure (d : ℕ)
    (σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)) : Prop :=
  ∀ (D : Set (EuclideanSpace ℝ (Fin (d - 1))))
    (S : EuclideanSpace ℝ (Fin (d - 1)) → EuclideanSpace ℝ (Fin d)),
    IsLocalParametrization d D S →
    ∀ A : Set (EuclideanSpace ℝ (Fin (d - 1))), MeasurableSet A → A ⊆ D →
      σ {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
          (u : EuclideanSpace ℝ (Fin d)) ∈ S '' A}
        = ∫⁻ y in A, ENNReal.ofReal |Matrix.det (paramMatrix d S y)| ∂volume

/-- **Surface measure of the unit sphere as a cone measure.** Let $d \ge 1$ and write $\lambda$
for Lebesgue measure on $\mathbb{R}^d$. The sphere measure of $\lambda$ (the cone measure, $d$
times the volume of the cone on a set over the unit sphere) is the surface measure of the unit
sphere $\mathbb{S}$: it satisfies the parametrized surface-integral identity for every local
parametrization and every Borel set, and for every Borel set $B \subseteq \mathbb{S}$ it
satisfies the open-cone formula
$\sigma(B) = d\,\lambda(\{tx : 0 < t < 1,\ x \in B\})$. The hypothesis $d \ge 1$ is the source
setting (the unit sphere of $\mathbb{R}^d$, parametrized from $\mathbb{R}^{d-1}$); the statement
does not use it.

Source: B. K. Driver, *Analysis Tools with Applications*, lecture notes, version of 9 June 2003
(https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde1.pdf):
the surface integral over a parametrized hypersurface, Definition 22.4, p. 513; the surface
measure of an embedded hypersurface, Definition 22.9, p. 516, and Remark 22.11, p. 517;
Lemma 22.12, p. 517, which takes a set whose closure is compact and lies in the image of one
parametrization, where the statement takes every Borel set; the surface measure of subsets of
spheres centred at $0$, Example 22.13, p. 518, which takes the closed segments $0 \le t \le 1$;
and the cone formula with the segments $0 < t \le 1$ as the definition of the surface measure of
the sphere, Definition 9.34, p. 217. The statement takes the open segments $0 < t < 1$. -/
theorem_wanted toSphere_isSurfaceMeasure {d : ℕ} (_hd : 1 ≤ d) :
    IsSurfaceMeasure d (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere ∧
    ∀ B : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1), MeasurableSet B →
      (MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere B
        = d * MeasureTheory.volume (Set.Ioo (0 : ℝ) 1 • (Subtype.val '' B))

end WantedExt.MeasureTheory.SphereSurfaceMeasureWanted
