/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.LinearAlgebra.Matrix.MatrixPowersDecay
public import MathlibExt.LinearAlgebra.Matrix.SplittingIteration
public import Mathlib.Analysis.Normed.Unbundled.AlgebraNorm
public import Mathlib.Logic.Function.Iterate

@[expose] public section

open Filter
open scoped Matrix.Norms.Operator Topology

namespace WantedExt.Analysis.StationaryIterationConvergenceWanted

/-- **Convergence of stationary iterations.** Let $G$ be a finite square complex matrix.
If its spectral radius is less than one, then $I-G$ is invertible. For every vector $f$,
the map $x\mapsto Gx+f$ has a unique fixed point $x^*$. For every initial vector $x_0$,
its iterates converge to $x^*$, and $x_k-x^*=G^k(x_0-x^*)$ for every natural number $k$.
Conversely, if the iterates converge for every $f$ and $x_0$, the spectral radius is less than one.

For a splitting $A=M-N$ with $M$ invertible, the iteration converges for every right-hand side
and initial vector if and only if the spectral radius of $M^{-1}N$ is less than one.
For any submultiplicative complex matrix norm $p$, the spectral radius of $G$ is at most $p(G)$;
thus $p(G)<1$ for some such norm suffices. Limits use the usual finite-dimensional topology.
The matrix index set may be empty.

Source: Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003,
§4.2.1, equation (4.30), Theorem 4.1 and Corollary 4.2.
<https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>

Source: J. W. Demmel, *Math 221: Applied Numerical Linear Algebra*, Berkeley, Fall 2024,
Lecture 12, *Splitting Methods*, 12 November 2024, splitting criterion and operator-norm lemmas.
<https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>

Source: Chi-Kwong Li, *Math 408: Advanced Linear Algebra*, Chapter 5, “Norms on matrices”,
spectral-radius theorem (a), for all submultiplicative matrix norms.
<https://www.math.wm.edu/~ckli/Courses/408/408note-5.pdf> -/
theorem_wanted stationary_iteration_convergence
    {ι : Type*} [Fintype ι] [DecidableEq ι] (G : Matrix ι ι ℂ) :
    (spectralRadius ℂ G < 1 →
      IsUnit (1 - G).det ∧
      ∀ f : ι → ℂ, ∃ xstar : ι → ℂ,
        (xstar = G.mulVec xstar + f ∧
          ∀ y : ι → ℂ, y = G.mulVec y + f → y = xstar) ∧
        ∀ x₀ : ι → ℂ,
          Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀)
            atTop (𝓝 xstar) ∧
          ∀ k : ℕ, (fun x ↦ G.mulVec x + f)^[k] x₀ - xstar =
            (G ^ k).mulVec (x₀ - xstar)) ∧
    ((∀ (f x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (fun x ↦ G.mulVec x + f)^[k] x₀) atTop (𝓝 l)) →
      spectralRadius ℂ G < 1) ∧
    (∀ (A : Matrix ι ι ℂ) (s : Matrix.Splitting A),
      (∀ (b x₀ : ι → ℂ), ∃ l : ι → ℂ,
        Tendsto (fun k : ℕ ↦ (s.step b)^[k] x₀) atTop (𝓝 l)) ↔
      spectralRadius ℂ s.iterationMatrix < 1) ∧
    (∀ p : AlgebraNorm ℂ (Matrix ι ι ℂ),
      spectralRadius ℂ G ≤ ENNReal.ofReal (p G)) ∧
    ((∃ p : AlgebraNorm ℂ (Matrix ι ι ℂ), p G < 1) → spectralRadius ℂ G < 1)

end WantedExt.Analysis.StationaryIterationConvergenceWanted
