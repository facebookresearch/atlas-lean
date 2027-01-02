/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! # Anderson's lemma for Gaussian convolutions -/

open MeasureTheory
open scoped NNReal ENNReal

namespace ProbabilityTheory

/-- **Anderson's lemma for Gaussian convolutions.** Let $d \ge 1$ and let $G$ be the centred
Gaussian law on $\mathbb R^d$ with real symmetric positive definite covariance matrix $S$.
The ATLAS roadmap presents the following claims together, crediting the works listed below.

* For every closed convex set $C$ with $-C=C$ and every $y \in \mathbb R^d$,
  $G(C+y) \le G(C)$, including the empty set and the zero shift.
* Let $\ell : \mathbb R^d \to [0,\infty)$ be even, with $\{x : \ell(x) \le c\}$ closed and
  convex for each $c \ge 0$. For every Borel probability measure $M$ on $\mathbb R^d$,
  $\int \ell\,dG \le \int \ell\,d(G*M)$, where $*$ denotes additive convolution.
  The integrals take values in $[0,\infty]$; the loss itself is finite.

Source: [ATLAS, *Anderson's lemma for Gaussian convolutions* (roadmap, hypotheses and
items 1 and 2 before the proof sketch)][atlasAndersonGaussian]. Its credits are
[T. W. Anderson, *The integral of a symmetric unimodal function over a symmetric convex set
and some probability inequalities* (Theorem 1) (not read; unverified)][anderson1955integral],
[A. W. van der Vaart, *Asymptotic Statistics*
(Lemma 8.5) (not read; unverified)][vaart1998asymptotic]
and [H. Strasser, *Mathematical Theory of Statistics*
(Lemma 38.4) (not read; unverified)][strasser1985mathematical]. -/
public theorem_wanted anderson_multivariateGaussian {d : ℕ} [NeZero d]
    (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef) :
    let G := multivariateGaussian 0 S
    (∀ C : Set (EuclideanSpace ℝ (Fin d)), IsClosed C → Convex ℝ C →
      (∀ x, -x ∈ C ↔ x ∈ C) → ∀ y, G ((fun x ↦ x + y) '' C) ≤ G C) ∧
    (∀ ℓ : EuclideanSpace ℝ (Fin d) → ℝ≥0, (∀ x, ℓ (-x) = ℓ x) →
      (∀ c, IsClosed {x | ℓ x ≤ c} ∧ Convex ℝ {x | ℓ x ≤ c}) →
      ∀ M : Measure (EuclideanSpace ℝ (Fin d)), IsProbabilityMeasure M →
        (∫⁻ x, (ℓ x : ℝ≥0∞) ∂G) ≤ ∫⁻ x, (ℓ x : ℝ≥0∞) ∂(G ∗ M))

-- Neither nonemptiness of the set nor a nonzero shift is required.
private example {d : ℕ} [NeZero d] (S : Matrix (Fin d) (Fin d) ℝ) (hS : S.PosDef)
    (h : ProofWanted.Stmt (anderson_multivariateGaussian S hS)) :
    let G := multivariateGaussian 0 S
    G ((fun x ↦ x + 0) '' ∅) ≤ G ∅ :=
  h.1 ∅ isClosed_empty convex_empty (by simp) 0

-- In dimension one, a point mass gives the risk of a deterministic shift.
private example (h : ProofWanted.Stmt (anderson_multivariateGaussian (d := 1) 1 Matrix.PosDef.one))
    (y : EuclideanSpace ℝ (Fin 1)) (ℓ : EuclideanSpace ℝ (Fin 1) → ℝ≥0)
    (he : ∀ x, ℓ (-x) = ℓ x) (hc : ∀ c, IsClosed {x | ℓ x ≤ c} ∧ Convex ℝ {x | ℓ x ≤ c}) :
    let G := multivariateGaussian 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (∫⁻ x, (ℓ x : ℝ≥0∞) ∂G) ≤ ∫⁻ x, (ℓ x : ℝ≥0∞) ∂(G.map (fun x ↦ x + y)) := by
  simpa only [Measure.conv_dirac] using h.2 ℓ he hc (Measure.dirac y) inferInstance

end ProbabilityTheory
