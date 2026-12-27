/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Facets of the equidistant cone, and the Chan–Robbins–Yuen polytope

Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$. The module `Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks` proves
that its equidistant cone $EDC_{KN_n}$ is the set of points satisfying the left, right, triangle
and covering inequalities ($n \ne 2$), that the equidistant cones of the rooted circular split
systems are exactly its faces, that circular split distances satisfy the Kalmanson condition,
and that the polytope $CRY_n$ of Chan, Robbins and Yuen is a face of the polytope of doubly
stochastic matrices; it also defines $CRY_n$, the truncated cone $PEDC_n$ and the lattice-point
counts used below. This module states what remains of the results of Kagy and Sullivant used
there: that each of the four families of inequalities consists of facet-defining inequalities,
that metrics satisfying the Kalmanson condition are circular split distances, the affine
isomorphism between $PEDC_n$ and $CRY_n$ with its consequence for Ehrhart series, and the
normalized volumes of $CRY_n$ and $PEDC_n$.

## References

* [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*][kagy2024equidistant]
* [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
  Geom. 9 (2025), 1–32 (not read; unverified)][kagy2025equidistant]
-/

public section

namespace WantedExt.Biology.Phylogenetics.EquidistantCircularSplitWanted

open Domains.Biology.Phylogenetics.EquidistantCircularSplitNetworks
open Finset Filter Topology

/-- **Facets of the equidistant cone of the complete circular split system.** Let $n \ne 2$. Write
$KN_n$ for the complete circular split system on the root $0$ and the leaves $1, \dots, n$: its
splits, each recorded by its side avoiding the root, are the intervals $\{p, \dots, q\}$ with
$1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Let $C = EDC_{KN_n}$ be its equidistant cone,
the set of the vectors $(\delta_{KN_n,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of
its splits under which all leaves are equally far from the root, where $\delta_{KN_n,a}(s, t)$ is
the total weight of the splits that contain exactly one of $s$ and $t$. The left, right, triangle
and covering inequalities are the following: for every $i$ with $2 \le i \le n - 1$ the three
conditions $\delta(1, i) \le \delta(1, i + 1)$ (left), $\delta(i, n) \le \delta(i - 1, n)$ (right)
and $\delta(i - 1, i + 1) \le \delta(i - 1, i) + \delta(i, i + 1)$ (triangle), and for all $i < j$
with $2 \le i < j \le n - 1$ the condition
$\delta(i, j) + \delta(i - 1, j + 1) \le \delta(i, j + 1) + \delta(i - 1, j)$ (covering). Each of
them can be written $0 \le \ell(\delta)$ for a linear functional $\ell$ on real vectors $\delta$
indexed by the leaf pairs, and each such $\ell$ defines a facet of $C$: the points of $C$ where
$\ell$ vanishes span a linear subspace whose dimension is one less than that of the span of $C$.
Conversely, every face $F$ of $C$ whose span has dimension one less than that of the span of $C$ is
the set of points of $C$ where one of these functionals vanishes. Here a face is a pointed subcone
$F$ of $C$ such that $\lambda u + w \in F$ for $u, w \in C$ and a real $\lambda > 0$ forces
$u \in F$. The value $n = 2$ is excluded: for $n = 2$ there is no left, right, triangle or covering
inequality, while $EDC_{KN_2}$ is the half-line $\delta(1, 2) \ge 0$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Theorem 4.1, p.
15)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 4.1, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem_wanted equidistantCone_complete_facets {n : ℕ} (hn : n ≠ 2) :
    (∀ ℓ ∈ facetInequalities n,
      Module.finrank ℝ (Submodule.span ℝ
          {v | v ∈ equidistantCone n (completeSplitSystem n) ∧ ℓ v = 0}) + 1 =
        Module.finrank ℝ (Submodule.span ℝ
          (equidistantCone n (completeSplitSystem n) : Set (leafPairs n → ℝ)))) ∧
    ∀ F : PointedCone ℝ (leafPairs n → ℝ),
      F.IsFaceOf (equidistantCone n (completeSplitSystem n)) →
      Module.finrank ℝ (Submodule.span ℝ (F : Set (leafPairs n → ℝ))) + 1 =
        Module.finrank ℝ (Submodule.span ℝ
          (equidistantCone n (completeSplitSystem n) : Set (leafPairs n → ℝ))) →
      ∃ ℓ ∈ facetInequalities n, (F : Set (leafPairs n → ℝ)) =
        {v | v ∈ equidistantCone n (completeSplitSystem n) ∧ ℓ v = 0}

/-- **Metrics satisfying the Kalmanson condition are circular split distances.** Take a finite set
$X$ with $m$ points and a metric $\delta$ on it: zero on the diagonal, symmetric, and satisfying the
triangle inequality. Suppose that for some circular ordering of $X$, given by a bijection
$\pi : \{0, \dots, m - 1\} \to X$, the Kalmanson condition holds: whenever $i < j < k < l$,
$\delta(\pi i, \pi j) + \delta(\pi k, \pi l) \le \delta(\pi i, \pi k) + \delta(\pi j, \pi l)$
together with
$\delta(\pi i, \pi l) + \delta(\pi j, \pi k) \le \delta(\pi i, \pi k) + \delta(\pi j, \pi l)$. Then
for some circular ordering $\sigma$ the function $\delta \circ \sigma$ is the distance function of a
weighted circular split system: $\delta(\sigma x, \sigma y) = \sum_A a_A \, \mathbf 1_A(x, y)$ for
all $x$ and $y$, with real weights $a_A \ge 0$ on the subsets $A$ of $\{0, \dots, m - 1\}$ that are
nonzero only on intervals $\{p, \dots, q\}$, where $\mathbf 1_A(x, y)$ is $1$ when exactly one of
$x$ and $y$ lies in $A$ and $0$ otherwise.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Theorem 3.8, p.
12)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 3.8, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem_wanted isCircularSplitDistance_of_isKalmanson {X : Type*} [Fintype X] {δ : X → X → ℝ}
    (hδ : WantedExt.Biology.ComputationalBiology.SplitDecompositionWanted.IsMetric δ)
    (hK : ∃ π : Fin (Fintype.card X) ≃ X, IsKalmanson fun i j => δ (π i) (π j)) :
    ∃ σ : Fin (Fintype.card X) ≃ X, IsCircularSplitDistance fun i j => δ (σ i) (σ j)

/-- **Affine isomorphism between the truncated equidistant cone and the Chan–Robbins–Yuen
polytope.** Write $KN_n$ for the complete circular split system on the root $0$ and the leaves
$1, \dots, n$: its splits, each recorded by its side avoiding the root, are the intervals
$\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than $\{1, \dots, n\}$. Let $EDC_{KN_n}$ be its
equidistant cone, the set of the vectors $(\delta_{KN_n,a}(i, j))_{1 \le i < j \le n}$ for the
weightings $a \ge 0$ of its splits under which all leaves are equally far from the root, where
$\delta_{KN_n,a}(s, t)$ is the total weight of the splits that contain exactly one of $s$ and $t$;
let $PEDC_n$ be the set of points $\delta$ of $EDC_{KN_n}$ with $\delta(1, n) \le 1$, and let
$CRY_n$ consist of the doubly stochastic real $n \times n$ matrices $x$ (nonnegative entries, and
every row sum and every column sum equal to $1$) with $x_{ij} = 0$ whenever $i - j > 1$, rows and
columns being numbered $0, \dots, n - 1$. There are affine maps $\varphi$ from the real $n \times n$
matrices to the space $\mathbb R^{\binom n2}$ of real vectors indexed by the leaf pairs
$1 \le i < j \le n$ and $\psi$ back that restrict to mutually inverse bijections between $CRY_n$ and
$PEDC_n$. Moreover $\varphi$ maps the affine lattice that the vertices of $CRY_n$ generate onto the
one that the vertices of $PEDC_n$ generate, and the Ehrhart series of the two polytopes, taken with
respect to the groups of integer combinations of their vertices, agree: for every $k$, their dilates
by $k$ contain equally many such combinations (`vertexLatticeCount`).

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Theorem 6.2, p.
33)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 6.2, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem_wanted truncatedEquidistantCone_affineIsomorphic_chanRobbinsYuen (n : ℕ) :
    ∃ (φ : Matrix (Fin n) (Fin n) ℝ →ᵃ[ℝ] (leafPairs n → ℝ))
      (ψ : (leafPairs n → ℝ) →ᵃ[ℝ] Matrix (Fin n) (Fin n) ℝ),
      φ '' chanRobbinsYuen n = truncatedEquidistantCone n ∧
      ψ '' truncatedEquidistantCone n = chanRobbinsYuen n ∧
      (∀ x ∈ chanRobbinsYuen n, ψ (φ x) = x) ∧
      (∀ δ ∈ truncatedEquidistantCone n, φ (ψ δ) = δ) ∧
      φ '' (affineSpan ℤ (Set.extremePoints ℝ (chanRobbinsYuen n)) : Set _) =
        (affineSpan ℤ (Set.extremePoints ℝ (truncatedEquidistantCone n)) : Set _) ∧
      ∀ k : ℕ, vertexLatticeCount (truncatedEquidistantCone n) k =
        vertexLatticeCount (chanRobbinsYuen n) k

/-- **Normalized volume of the Chan–Robbins–Yuen polytope.** Let $CRY_n$ consist of the doubly
stochastic real $n \times n$ matrices $x$ (nonnegative entries, and every row sum and every column
sum equal to $1$) with $x_{ij} = 0$ whenever $i - j > 1$, rows and columns being numbered
$0, \dots, n - 1$, and let $d$ be its dimension, that of the real vector space spanned by the
differences of its points. Its normalized volume is $\prod_{i=1}^{n-2} \mathrm{Cat}(i)$, where
$\mathrm{Cat}(i) = \frac{1}{i+1}\binom{2i}{i}$ are the Catalan numbers: as $k \to \infty$, the
number of points of the dilate $kCRY_n$ that are integer combinations of vertices of $CRY_n$,
divided by $k^d$, tends to $\prod_{i=1}^{n-2} \mathrm{Cat}(i) / d!$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Section 6, p.
32)][kagy2024equidistant]. -/
theorem_wanted chanRobbinsYuen_normalizedVolume (n : ℕ) :
    Tendsto (fun k : ℕ => (vertexLatticeCount (chanRobbinsYuen n) k : ℝ) /
        (k : ℝ) ^ Module.finrank ℝ (vectorSpan ℝ (chanRobbinsYuen n))) atTop
      (𝓝 ((∏ i ∈ Icc 1 (n - 2), (catalan i : ℝ)) /
        ((Module.finrank ℝ (vectorSpan ℝ (chanRobbinsYuen n))).factorial : ℝ)))

/-- **Normalized volume of the truncated equidistant cone.** Write $KN_n$ for the complete circular
split system on the root $0$ and the leaves $1, \dots, n$: its splits, each recorded by its side
avoiding the root, are the intervals $\{p, \dots, q\}$ with $1 \le p \le q \le n$ other than
$\{1, \dots, n\}$. Let $EDC_{KN_n}$ be its equidistant cone, the set of the vectors
$(\delta_{KN_n,a}(i, j))_{1 \le i < j \le n}$ for the weightings $a \ge 0$ of its splits under which
all leaves are equally far from the root, where $\delta_{KN_n,a}(s, t)$ is the total weight of the
splits that contain exactly one of $s$ and $t$, let $PEDC_n$ be the set of points $\delta$ of
$EDC_{KN_n}$ with $\delta(1, n) \le 1$ (all of $EDC_{KN_n}$ for $n \le 1$), and let $d$ be its
dimension, that of the real vector space spanned by the differences of its points. Its normalized
volume is $\prod_{i=1}^{n-2} \mathrm{Cat}(i)$, where $\mathrm{Cat}(i) = \frac{1}{i+1}\binom{2i}{i}$
are the Catalan numbers: as $k \to \infty$, the number of points of the dilate $kPEDC_n$ that are
integer combinations of vertices of $PEDC_n$, divided by $k^d$, tends to
$\prod_{i=1}^{n-2} \mathrm{Cat}(i) / d!$.

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks* (Section 6, p. 32, and
Theorem 6.2, p. 33)][kagy2024equidistant].

Source: [B. Kagy and S. Sullivant, *Equidistant Circular Split Networks*, SIAM J. Appl. Algebra
Geom. 9 (2025) (Theorem 6.2, numbered as in arXiv:2402.11032)
(not read; unverified)][kagy2025equidistant]. -/
theorem_wanted truncatedEquidistantCone_normalizedVolume (n : ℕ) :
    Tendsto (fun k : ℕ => (vertexLatticeCount (truncatedEquidistantCone n) k : ℝ) /
        (k : ℝ) ^ Module.finrank ℝ (vectorSpan ℝ (truncatedEquidistantCone n))) atTop
      (𝓝 ((∏ i ∈ Icc 1 (n - 2), (catalan i : ℝ)) /
        ((Module.finrank ℝ (vectorSpan ℝ (truncatedEquidistantCone n))).factorial : ℝ)))

end WantedExt.Biology.Phylogenetics.EquidistantCircularSplitWanted
