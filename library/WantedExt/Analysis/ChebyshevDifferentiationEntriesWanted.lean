/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Numerical.ChebyshevDifferentiation

/-!
# Entries of the Chebyshev differentiation matrix

For $N \ge 1$, let $x_j = \cos(j\pi/N)$, $j = 0, \dots, N$, be the Chebyshev points, and let
$c_0 = c_N = 2$ and $c_i = 1$ for $1 \le i \le N - 1$. The Chebyshev spectral differentiation
matrix $D_N$ has the corner entries $(D_N)_{00} = (2N^2 + 1)/6$ and $(D_N)_{NN} = -(2N^2 + 1)/6$,
the other diagonal entries $(D_N)_{jj} = -x_j/(2(1 - x_j^2))$ for $1 \le j \le N - 1$, and the
off-diagonal entries $(D_N)_{ij} = (c_i/c_j)(-1)^{i+j}/(x_i - x_j)$ for $i \ne j$. This module
states that result as a wanted statement.

## Conventions

* The matrix is `MathlibExt.Analysis.Numerical.chebDifferentiation N`: complex entries, rows and
  columns indexed by `Fin (N + 1)` in the order of the points $x_0 = 1, \dots, x_N = -1$.

## References

* As stated on the repository page [Entries of the Chebyshev differentiation matrix](https://github.com/facebookresearch/atlas-lean/blob/752a224cc55daeddb66c167848234ef07451401f/graph/roadmap/Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/spectral-collocation-methods/entries-of-the-chebyshev-differentiation-matrix.md),
  which credits L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
  Differential Equations*, 1996 (Section 8.2, the coefficients (8.2.2) and Theorem 8.4 ("Chebyshev
  spectral differentiation")) (not read; unverified)
-/

public section

namespace MathlibExt.Analysis.Numerical

open Polynomial

/-- **Entries of the Chebyshev differentiation matrix.** Let $N \ge 1$, let
$x_j = \cos(j\pi/N)$ for $j = 0, \dots, N$ be the Chebyshev points, and let $c_0 = c_N = 2$ and
$c_i = 1$ for $1 \le i \le N - 1$. Let $D_N$ be the Chebyshev spectral differentiation matrix: its
$(i, j)$ entry is the derivative at $x_i$ of the polynomial of degree at most $N$ that takes the
value $1$ at $x_j$ and $0$ at the other points. Then

$$
(D_N)_{00} = \frac{2N^2 + 1}{6}, \qquad (D_N)_{NN} = -\frac{2N^2 + 1}{6}, \qquad
(D_N)_{jj} = \frac{-x_j}{2(1 - x_j^2)} \quad (1 \le j \le N - 1),
$$

and $(D_N)_{ij} = \frac{c_i}{c_j} \frac{(-1)^{i+j}}{x_i - x_j}$ for $i \ne j$. For $N = 0$ there
is one point and $D_0$ is the zero $1 \times 1$ matrix, which is why $N \ge 1$ is assumed.

Source: as stated on the repository page [Entries of the Chebyshev differentiation matrix](https://github.com/facebookresearch/atlas-lean/blob/752a224cc55daeddb66c167848234ef07451401f/graph/roadmap/Analysis/numerical-analysis/quadrature-interpolation-and-differentiation/spectral-collocation-methods/entries-of-the-chebyshev-differentiation-matrix.md),
which credits L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial
Differential Equations*, 1996 (Section 8.2, the coefficients (8.2.2) and Theorem 8.4 ("Chebyshev
spectral differentiation")) (not read; unverified). -/
public theorem_wanted chebDifferentiation_entries (n : ℕ) (hn : 1 ≤ n) :
    chebDifferentiation n 0 0 = (2 * (n : ℂ) ^ 2 + 1) / 6 ∧
      chebDifferentiation n (Fin.last n) (Fin.last n) = -(2 * (n : ℂ) ^ 2 + 1) / 6 ∧
      (∀ j : Fin (n + 1), j ≠ 0 → j ≠ Fin.last n →
        chebDifferentiation n j j =
          -(Chebyshev.node n j : ℂ) / (2 * (1 - (Chebyshev.node n j : ℂ) ^ 2))) ∧
      ∀ i j : Fin (n + 1), i ≠ j →
        chebDifferentiation n i j =
          (if i = 0 ∨ i = Fin.last n then 2 else 1) / (if j = 0 ∨ j = Fin.last n then 2 else 1) *
            ((-1) ^ ((i : ℕ) + j) / ((Chebyshev.node n i : ℂ) - Chebyshev.node n j))

end MathlibExt.Analysis.Numerical
