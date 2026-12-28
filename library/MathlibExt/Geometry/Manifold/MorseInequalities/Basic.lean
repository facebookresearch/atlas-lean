/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomology
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs

/-!
# Relative real singular homology of pairs of subsets

For subsets $A$ and $X$ of a topological space $M$ and $k \in \mathbb{N}$, this file defines the
real singular homology $H_k(X, X \cap A; \mathbb{R})$ of the pair $(X, X \cap A)$, and the
vocabulary used by the proof of the Morse inequalities: pairs whose relative homology vanishes,
pairs with the relative homology of a disk modulo its boundary sphere, and the alternating
partial sums of relative Betti numbers.
-/

@[expose] public section

open CategoryTheory AlgebraicTopology

namespace MathlibExt.Geometry.Manifold.MorseInequalities

variable {M : Type} [TopologicalSpace M]

/-- **Relative real singular homology of subsets.** For subsets $X, A$ of a space $M$ and
$k \in \mathbb{N}$, the singular homology $H_k(X, X \cap A; \mathbb{R})$ with real coefficients. -/
noncomputable abbrev relHom (X A : Set M) (k : ℕ) : ModuleCat.{0} ℝ :=
  (relativeSingularHomologyFunctor (ModuleCat.{0} ℝ) (ModuleCat.of ℝ ℝ) k).obj
    (TopPair.ofSubset (X := TopCat.of X) {x : X | (x : M) ∈ A})

/-- **Pairs with finite-dimensional relative homology.** The pair $(X, A)$ of subsets of $M$ has
$\dim_{\mathbb{R}} H_k(X, X \cap A; \mathbb{R}) < \infty$ for every $k$. -/
def HasFiniteRelHomology (X A : Set M) : Prop :=
  ∀ k, Module.Finite ℝ (relHom X A k)

/-- **Acyclic pairs.** The pair $(X, A)$ of subsets of $M$ has
$H_k(X, X \cap A; \mathbb{R}) = 0$ for every $k$. -/
def IsAcyclicPair (X A : Set M) : Prop :=
  ∀ k, Limits.IsZero (relHom X A k)

/-- **Handle pairs.** The pair $(X, A)$ of subsets of $M$ has the real relative homology of
$(D^{d}, S^{d-1})$: $H_k(X, X \cap A; \mathbb{R})$ is finite-dimensional of dimension $1$ when
$k = d$ and $0$ otherwise. -/
def IsHandlePair (X A : Set M) (d : ℕ) : Prop :=
  ∀ k, Module.Finite ℝ (relHom X A k) ∧
    Module.finrank ℝ (relHom X A k) = if k = d then 1 else 0

/-- **Alternating sums of relative Betti numbers.** For subsets $X, A$ of $M$ and
$k \in \mathbb{N}$, the integer
$\sum_{j=0}^{k} (-1)^{k-j} \dim_{\mathbb{R}} H_j(X, X \cap A; \mathbb{R})$, where an infinite
dimension counts as $0$. -/
noncomputable def relAltSum (X A : Set M) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (Module.finrank ℝ (relHom X A j) : ℤ)

end MathlibExt.Geometry.Manifold.MorseInequalities
