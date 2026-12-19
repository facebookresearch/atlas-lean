/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Convex.EllipsoidMethod
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace WantedExt.Geometry.JohnTheoremWanted

open MeasureTheory Matrix MathlibExt.Analysis.Convex.EllipsoidMethod

/-- **John's theorem for the minimal-volume enclosing ellipsoid.** Let $d \ge 1$ and let
$C \subset \mathbb{R}^d$ be a convex body, that is, a compact convex set with nonempty interior.
Suppose the closed Euclidean unit ball $\mathbb{B} = \{x : \|x\| \le 1\}$, that is, the ellipsoid
$E(0, I)$, contains $C$ and has the least volume among all ellipsoids containing $C$. Then there
are contact points $u_1, \dots, u_M \in C$ with $\|u_i\| = 1$, where $M \le d(d+1)/2 + 1$, and
weights $\mu_1, \dots, \mu_M \ge 0$ with $\sum_{i=1}^{M} \mu_i = 1$, such that
$x = d \sum_{i=1}^{M} \mu_i \langle x, u_i \rangle u_i$ for every $x \in \mathbb{R}^d$,
equivalently $\sum_{i=1}^{M} \mu_i u_i u_i^T = I_d / d$.

Source: S. Bubeck and N. Cesa-Bianchi, *Regret Analysis of Stochastic and Nonstochastic
Multi-armed Bandit Problems*, Foundations and Trends in Machine Learning 5(1) (2012), Section 5.1,
Theorem 5.1, also S. Bubeck,
N. Cesa-Bianchi and S. M. Kakade, *Towards Minimax Policies for Online Linear Optimization with
Bandit Feedback*, COLT 2012, Section 3, Theorem 3. -/
theorem_wanted johnTheorem (d : ℕ) (hd : 1 ≤ d) (C : Set (Fin d → ℝ))
    (hconv : Convex ℝ C) (hcomp : IsCompact C) (hInt : (interior C).Nonempty)
    (hsub : C ⊆ ellipsoid (0 : Fin d → ℝ) (1 : Matrix (Fin d) (Fin d) ℝ))
    (hmin : ∀ (a : Fin d → ℝ) (A : Matrix (Fin d) (Fin d) ℝ), A.PosDef →
      C ⊆ ellipsoid a A →
      volume (ellipsoid (0 : Fin d → ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
        volume (ellipsoid a A)) :
    ∃ (M : ℕ) (u : Fin M → (Fin d → ℝ)) (μ : Fin M → ℝ),
      M ≤ d * (d + 1) / 2 + 1 ∧
      (∀ i, u i ∈ C) ∧
      (∀ i, u i ⬝ᵥ u i = 1) ∧
      (∀ i, 0 ≤ μ i) ∧
      (∑ i, μ i = 1) ∧
      (∀ (x : Fin d → ℝ), x = (d : ℝ) • ∑ i, μ i • ((x ⬝ᵥ u i) • u i)) ∧
      (∑ i, μ i • vecMulVec (u i) (u i) = (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))

end WantedExt.Geometry.JohnTheoremWanted
