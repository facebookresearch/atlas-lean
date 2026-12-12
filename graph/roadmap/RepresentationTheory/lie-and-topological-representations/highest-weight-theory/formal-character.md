# Formal character of a finite-dimensional Lie algebra module

Let $\mathfrak h$ be a Cartan subalgebra of a finite-dimensional complex semisimple Lie algebra $\mathfrak g$. Let $V$ be a finite-dimensional $\mathfrak g$-module and $P$ the weight lattice. Write $e^\mu$ for the basis element of the integral group ring $\mathbb Z[P]$ indexed by $\mu$, with multiplication $e^\mu e^\nu=e^{\mu+\nu}$. The formal character of $V$ is

$$
\operatorname{ch} V=\sum_{\mu\in P}(\dim_{\mathbb C}V[\mu])e^\mu.
$$

## Depends on

- [Ordinary weight spaces of a Lie algebra action](cartan-weight-spaces.md)
- [Integral and dominant integral weights](integral-and-dominant-integral-weights.md)
- [Finite-dimensional modules decompose into integral weight spaces](finite-dimensional-weight-decomposition.md)
- [Dimension of a finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

None.

## Sources

Source: Dietrich Burde, *Lie algebras and representation theory* (2021 lecture notes), §3.4, Definition 3.4.6 and preceding paragraph, p. 103.

Source: Alexander Kirillov Jr., [*Introduction to Lie Groups and Lie Algebras*](https://www.math.stonybrook.edu/~kirillov/liegroups/liegroups.pdf) (author’s PDF, SHA-256 `0d67678c971b449045524c6c5572a7c10f40a330edea15af79fc1361b6a71351`), §8.1, Theorem 8.2, (8.4)–(8.5) and Definition 8.4, p. 132, for support in the weight lattice and the exponential notation. The ambient group algebra there has complex coefficients.

Source: N. Lai, [*Representations of complex Lie algebras and Weyl character formula. Part 2*](https://math.mit.edu/~rud/592-satake/nick2.pdf), §1, p. 1, first two paragraphs and the definition of the character map: the weight-lattice group ring has integer coefficients, basis multiplication adds the weights, and the coefficient at a weight is the dimension of its weight space.
