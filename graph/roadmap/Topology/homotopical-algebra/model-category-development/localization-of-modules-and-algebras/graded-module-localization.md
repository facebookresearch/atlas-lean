# Algebraic localization of a graded module

Let $R$ be a commutative algebra over the sphere spectrum and $M$ an
$R$-module of cell $R$-module homotopy type. Write $R_*=\pi_*R$ for
the graded coefficient ring and $N_*=\pi_*M$ for the graded left
$R_*$-module of homotopy groups. Let $X$ be a set of homogeneous
elements of $R_*$ with a countably cofinal system of finite products.
Module maps here are $R_*$-linear and preserve the integer grading.

Call a graded module $P_*$ **$X$-local** if, for every $x\in X$ of
degree $d$ and every $k\in\mathbb Z$, multiplication by $x$ is a
bijection $P_k\to P_{k+d}$.

An **algebraic localization** of $N_*$ at $X$ is a graded module map
$\ell:N_*\to N_*[X^{-1}]$ with $X$-local target such that for every
$X$-local graded module $P_*$ each map $f:N_*\to P_*$ has a unique
factorization $f=g\circ\ell$ by a graded module map
$g:N_*[X^{-1}]\to P_*$. This defines the localization map on the whole
graded module, with a component $\ell_k:N_k\to (N_*[X^{-1}])_k$ for
every $k\in\mathbb Z$.

## Depends on

- [Topological models for sphere algebras and their modules](module-models.md)
- [Homotopy groups of a spectrum](../../../algebraic-topology/stable-homotopy-theory/stable-homotopy-groups.md)
- [Ring spectra](../../../algebraic-topology/stable-homotopy-theory/ring-spectra.md)
- [Graded objects as indexed families](../../../../CategoryTheory/constructions-of-categories/products-sums-and-joins-of-categories/graded-objects-as-indexed-families/statement.md)
- [Scalar multiplication with graded values](../../../../Algebra/graded-structures/scalar-multiplication-with-graded-values/statement.md)

## Expansion

The notation $N_*[X^{-1}]$ presupposes that an algebraic localization exists; [its existence and uniqueness up to a unique isomorphism](existence-of-graded-module-localizations.md) have a page of their own, with an explicit colimit along the countably cofinal system of products. No further steps need pages.

## Sources

- A. D. Elmendorf, I. Kriz, M. A. Mandell and J. P. May,
  [*Rings, Modules, and Algebras in Stable Homotopy Theory*](https://math.uchicago.edu/~may/BOOKS/EKMM.pdf#page=107),
  Mathematical Surveys and Monographs **47**, American Mathematical Society, 1997,
  III, Proposition 1.7, p. 53; V, (1.3), p. 92; V, (1.14) and the
  preceding sentence, p. 94, for the notation $(\pi_*M)[X^{-1}]$ and
  its algebraic meaning.
