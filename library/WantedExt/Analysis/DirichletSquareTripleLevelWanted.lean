/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.DirichletSpectrum
public import MathlibExt.Analysis.PDE.DirichletSquareModes

/-!
# The first Dirichlet level of multiplicity three on the square

For the Dirichlet Laplacian $-\Delta$ on the open square $(0,\pi)^2$, the first eigenvalue of
multiplicity greater than two is $50$, and the sine modes $u_{17}$, $u_{71}$ and $u_{55}$ form a
basis of its eigenspace. This file states the result as a wanted theorem. The ordered
representations of the levels as sums of two positive squares, and the fact that the three modes
are linearly independent eigenfunctions for $50$, are proved in
`MathlibExt.Analysis.PDE.DirichletSquareModes`.

## References

* [V. Ivrii, *Partial Differential Equations* (not read; unverified)][ivrii2021pde]
-/

@[expose] public section

namespace WantedExt.Analysis

open DirichletLaplacian

/-- **The first Dirichlet level of multiplicity three on the square.** Let $\Omega = (0,\pi)^2$ be
the open square in $\mathbb{R}^2$ and, for natural numbers $p$ and $q$, let $u_{pq}$ be the sine
mode equal to $\sin(px)\sin(qy)$ on $\Omega$ and to $0$ outside it. Then:

- there is a nonnegative discrete spectrum $S_0 \le S_1 \le \cdots$ that is the Dirichlet spectrum
  of $\Omega$, that is, $S_j$ is the variational eigenvalue $\lambda_j(\Omega)$ for every $j \ge 0$;
  the value $50$ occurs in it exactly three times, and every real number below $50$ occurs in it
  at most twice, so that $50$ is the first eigenvalue of the Dirichlet Laplacian $-\Delta$ on
  $\Omega$ of multiplicity greater than two;
- the modes $u_{17}$, $u_{71}$ and $u_{55}$ form a basis of the Dirichlet eigenspace of $\Omega$
  for $50$, the space of the functions $u$ on $\mathbb{R}^2$ that are continuous, vanish outside
  $\Omega$, are twice continuously differentiable on $\Omega$ and satisfy $-\Delta u = 50 u$
  there, where $\Delta$ is the Laplacian; in particular this eigenspace has dimension three.

Sources:
- [V. Ivrii, *Partial Differential Equations* (§13.3.2, Example 13.3.1, (13.3.1) and part (j),
  p. 373) (not read; unverified)][ivrii2021pde]
- [V. Ivrii, *Partial Differential Equations* (Theorem 13.2.2(i),
  p. 365) (not read; unverified)][ivrii2021pde] -/
public theorem_wanted first_triple_dirichlet_level_on_square :
    (∃ S : NonnegativeDiscreteSpectrum, S.IsDirichletSpectrum openSquare ∧
      {j | S j = 50}.ncard = 3 ∧ ∀ μ : ℝ, μ < 50 → {j | S j = μ}.ncard ≤ 2) ∧
    ∃ b : Module.Basis (Fin 3) ℝ (eigenspace openSquare 50),
      ∀ i, (b i : EuclideanSpace ℝ (Fin 2) → ℝ) =
        ![squareMode 1 7, squareMode 7 1, squareMode 5 5] i

end WantedExt.Analysis
