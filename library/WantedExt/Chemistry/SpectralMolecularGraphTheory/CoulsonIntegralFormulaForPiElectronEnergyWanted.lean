/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Domains.Chemistry.SpectralMolecularGraphTheory.SpectralInvariants

/-!
# Coulson's integral formula for total π-electron energy

Coulson's integral formula expresses the energy of a graph, the sum of the absolute values of its
adjacency eigenvalues, as an integral over the real line of a rational function built from the
characteristic polynomial, in a complex and in a real form.
-/

@[expose] public section

open Domains.Chemistry.SpectralMolecularGraphTheory

namespace WantedExt.Chemistry.SpectralMolecularGraphTheory

/-- **Coulson's integral formula, complex form.** Let $G$ be a finite simple graph with $n$
vertices, adjacency matrix $A$, adjacency eigenvalues $\lambda_1, \dots, \lambda_n$ (with
multiplicity), characteristic polynomial $\varphi(G, z) = \det(zI - A)$ over $\mathbb{C}$ and
energy $E(G) = \sum_j |\lambda_j|$. For real $x$ let $f(x) = \sum_j \lambda_j / (\lambda_j - ix)$,
where a term with $\lambda_j = 0$ is taken to be $0$, also at $x = 0$. Then:

* for every real $x \ne 0$, $\varphi(G, ix) \ne 0$ and
  $f(x) = n - ix\,\varphi'(G, ix) / \varphi(G, ix)$;
* $f$ is continuous on $\mathbb{R}$, and $f(0)$ is the rank of $A$;
* $f$ is Lebesgue integrable on $\mathbb{R}$;
* $E(G) = \frac{1}{\pi} \int_{-\infty}^{\infty} f(x)\,dx$.

The graph with no vertices is included.

Source: [I. Gutman, *What chemists could not see without mathematics: dependence of total π-electron energy on molecular structure*, Xjenza 10 (2005) 3–7 (p. 4, Eq. (3))](http://staff.um.edu.mt/jgri1/xjenza/articles/10/10_003_gutman.pdf)
and [A. E. Brouwer and W. H. Haemers, *Spectra of Graphs*, author's version of February 1, 2011 (§5.7, Exercise 3, p. 89)](https://www.win.tue.nl/~aeb/2WF02/spectra.pdf#page=99),
crediting C. A. Coulson (Proc. Cambridge Philos. Soc. 36, 1940), for
$E(G) = \frac{1}{\pi} \int_{-\infty}^{\infty} \big(n - ix\,\varphi'(G, ix)/\varphi(G, ix)\big)\,dx$;
the cited sources do not prove the other items. -/
public theorem_wanted coulson_integral_complex {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∀ x : ℝ, x ≠ 0 →
      (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ)) ≠ 0 ∧
      coulsonIntegrand G x = (Fintype.card V : ℂ) - Complex.I * (x : ℂ) *
        (Polynomial.derivative (G.adjMatrix ℂ).charpoly).eval (Complex.I * (x : ℂ)) /
          (G.adjMatrix ℂ).charpoly.eval (Complex.I * (x : ℂ))) ∧
      Continuous (coulsonIntegrand G) ∧
      coulsonIntegrand G 0 = ((G.adjMatrix ℝ).rank : ℂ) ∧
      MeasureTheory.Integrable (coulsonIntegrand G) ∧
      (graphEnergy G : ℂ) = (1 / (Real.pi : ℂ)) * ∫ x : ℝ, coulsonIntegrand G x

/-- **Coulson's integral formula, real form.** Let $G$ be a finite simple graph with $n$ vertices,
$m$ edges and energy $E(G)$, and let $a_k$ be the coefficient of $x^{n-k}$ in $\det(xI - A)$, with
$a_k = 0$ for $k > n$. Let $g(x)$ be

$$\frac{1}{x^2} \ln \Big[ \Big( \sum_{j=0}^{n} (-1)^j a_{2j} x^{2j} \Big)^2 +
\Big( \sum_{j=0}^{n} (-1)^j a_{2j+1} x^{2j+1} \Big)^2 \Big]$$

for real $x \ne 0$, and $g(0) = 2m$. Then $g$ is continuous on $\mathbb{R}$, so that the
expression above tends to $2m$ as $x \to 0$; $g$ is Lebesgue integrable on $\mathbb{R}$; and
$E(G) = \frac{1}{2\pi} \int_{-\infty}^{\infty} g(x)\,dx$.

Source: [B. Huo, X. Li and Y. Shi, *Complete solution to a conjecture on the maximal energy of unicyclic graphs*, arXiv:1011.4658v1, 2010 (§1, p. 2)](https://arxiv.org/pdf/1011.4658v1#page=2),
crediting I. Gutman and O. E. Polansky (*Mathematical Concepts in Organic Chemistry*, Springer,
1986), for $E(G) = \frac{1}{2\pi} \int_{-\infty}^{\infty} g(x)\,dx$ with the sums running up to
$\lfloor n/2 \rfloor$; the cited source does not prove continuity at $0$ or integrability. -/
public theorem_wanted coulson_integral_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Continuous (coulsonRealIntegrand G) ∧
      MeasureTheory.Integrable (coulsonRealIntegrand G) ∧
      graphEnergy G = (1 / (2 * Real.pi)) * ∫ x : ℝ, coulsonRealIntegrand G x

end WantedExt.Chemistry.SpectralMolecularGraphTheory
