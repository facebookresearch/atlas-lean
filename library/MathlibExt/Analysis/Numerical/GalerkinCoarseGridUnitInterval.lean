/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Numerical.GalerkinCoarseGrid

/-!
# Galerkin coarse-grid operator for the model problem on the unit interval

The Galerkin coarse-grid identity `P_H A_h Q_H = A_H` for the second-difference matrix of
`-u''` with zero boundary values on `[0, 1]`, with `N = 2 * (m + 1) ≥ 4` fine intervals of
length `h = 1 / N` and coarse spacing `H = 2 * h`. It is the case `h = 1 / N` of
`Matrix.fullWeighting1D_mul_dirichletMatrix1D`.

## References

* D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
  version prepared for 2017–2018, University of Minnesota, MATH 8445–8446, Chapter 3, §3:
  the prolongation (3.9), the restriction `P_H = (1/2) Q_Hᵀ` and Algorithm 3.1.
  <https://www-users.cse.umn.edu/~arnold/8445-8446.17-18/notes.pdf>
-/

namespace Matrix

/-- **Galerkin coarse-grid operator for the one-dimensional model problem.** Let $m \ge 1$,
let $N = 2(m + 1)$, so that $N \ge 4$ is even, let $h = 1/N$ and $H = 2h$. Let
$A_h = h^{-2}\,\mathrm{tridiag}(-1, 2, -1)$ of size $N - 1 = 2m + 1$ and
$A_H = H^{-2}\,\mathrm{tridiag}(-1, 2, -1)$ of size $N/2 - 1 = m$ be the second-difference
matrices of $-u''$ with zero boundary values on the fine and the coarse grid
(`dirichletMatrix1D`). Index the fine unknowns by the nodes $ih$, $1 \le i \le N - 1$, and the
coarse ones by $JH = 2Jh$, $1 \le J \le N/2 - 1$; the Lean indices are $i - 1$ and $J - 1$. Let
$Q_H$ be linear interpolation (`linearProlongation1D m`): $(Q_H e)_{2J} = e_J$ for
$1 \le J \le N/2 - 1$ and $(Q_H e)_{2J+1} = \frac12 (e_J + e_{J+1})$ for
$0 \le J \le N/2 - 1$, with $e_0 = e_{N/2} = 0$, and let $P_H = \frac12 Q_H^{\mathsf T}$ be full
weighting (`fullWeighting1D m`). Then
$$P_H\, A_h\, Q_H = A_H .$$
The hypothesis $m \ge 1$, that is $N \ge 4$, restricts the statement to the grids of the source;
the proof does not use it.

Source: D. N. Arnold, *Lecture notes on Numerical Analysis of Partial Differential Equations*,
2017–2018 version, Chapter 3, §3: the prolongation (3.9), the restriction
$P_H = \frac12 Q_H^{\mathsf T}$ and Algorithm 3.1, which forms $A_H = P_H A_h Q_H$. Where the
notes display the identity itself, restriction and prolongation stand in the reversed order, and
that product does not have the coarse size. -/
public theorem fullWeighting1D_mul_dirichletMatrix1D_unitInterval (m : ℕ) (_hm : 1 ≤ m) :
    fullWeighting1D m * dirichletMatrix1D (2 * m + 1) (1 / (2 * ((m : ℝ) + 1))) *
        linearProlongation1D m =
      dirichletMatrix1D m (2 * (1 / (2 * ((m : ℝ) + 1)))) :=
  fullWeighting1D_mul_dirichletMatrix1D m _

end Matrix
