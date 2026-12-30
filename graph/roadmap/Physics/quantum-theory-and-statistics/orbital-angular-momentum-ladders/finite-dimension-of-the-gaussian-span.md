# Finite dimension of the Gaussian span

For every integer $k\ge 0$, the space $\mathcal D_k$ of functions $x\mapsto P(x)e^{-|x|^2/2}$ on $\mathbb R^3$, with $P$ a complex polynomial of total degree at most $k$ (including the zero polynomial), is finite-dimensional over $\mathbb C$.

## Depends on

- [Polynomial Gaussians of bounded total degree](polynomial-gaussians-of-bounded-total-degree.md)
- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)

## Proof depends on

- [Number of Cartesian exponent triples of a given degree](../../../Chemistry/quantum-chemistry-and-spectroscopy/gaussian-basis-sets/cartesian-shell-card.md): count the exponent triples indexing the generators one total degree at a time, from $0$ through $k$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=222), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §8.2, p. 210, the sentence introducing (8.23).
- Mathlib v4.36.0, [`FiniteDimensional.span_of_finite`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/FiniteDimensional/Defs.lean#L198-L200): the general finite-span lemma, checked with `#print axioms`.
