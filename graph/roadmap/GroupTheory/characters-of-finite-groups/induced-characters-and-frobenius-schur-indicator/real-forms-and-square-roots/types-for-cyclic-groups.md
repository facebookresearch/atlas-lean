# Types of irreducible representations of a cyclic group

Let $n\geq 1$ and write $[m]$ for the class of $m\in\mathbb Z$ in $\mathbb Z/n\mathbb Z$. Up to isomorphism, among the irreducible complex representations of $\mathbb Z/n\mathbb Z$, the trivial representation is of real type. When $n$ is even, there is one further representation of real type, the one-dimensional representation in which $[m]$ acts by $(-1)^m$. All the other irreducibles are of complex type.

## Depends on

- [Frobenius–Schur indicator](../frobenius-schur-indicator.md)
- [Isomorphism classes of simple representations](../../burnside-s-p-a-q-b-theorem/irr.md)
- [Cyclic group](../../../group-basics/cyclic-groups/cyclic-group.md)
- [The trivial irreducible class](../../burnside-s-p-a-q-b-theorem/triv.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Characters of simple representations of a finite abelian group are homomorphisms](../../../../RepresentationTheory/finite-group-representations/representations-of-finite-abelian-groups/abelian-simple-char-is-hom.md)
- [Character of the dual representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/char-dual-eq-conj.md)
- [Characters determine irreducible representations](../../burnside-s-p-a-q-b-theorem/char-fun-inj.md)
- [Real type and realization over the real numbers](real-type-and-real-forms.md)

## Sources

Source: S. Basu and S. Ghosh, [*Equivariant maps related to the topological Tverberg conjecture*](https://arxiv.org/pdf/1510.01470v2), arXiv:1510.01470v2, §3.1, opening display and its explanation, p. 6, for the trivial and sign real lines and for the remaining conjugate pairs of complex characters with two-dimensional real restrictions.

Source: C. Teleman, [*Representation Theory*](https://math.berkeley.edu/~teleman/math/RepThry.pdf), Lent 2005, §2.5, Proposition 2.6, p. 4, for the parametrization of complex irreducibles by the root of unity acting on a generator.

Source: J. W. Robbin, [*Real, Complex, and Quarternionic Representations*](https://people.math.wisc.edu/~jwrobbin/angelic/RCH-G.pdf), 10 March 2006, §2, Definition 4 and Corollaries 6 and 8, pp. 4–5, for the types corresponding to real forms and distinct dual pairs.

Source: Mathlib, [`Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Irreducible.lean#L90 "Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative"): a finite-dimensional irreducible representation of a commutative monoid over an algebraically closed field has dimension one.

Source: J. Davighi, B. Gripaios and N. Lohitsiri, [*Anomalies of non-Abelian finite groups via cobordism*](https://arxiv.org/pdf/2207.10700v2), §4.1, p. 11, between (4.6) and (4.7), for the cyclic characters, and §2.1, (2.6), p. 7, for the indicator test. For even $n$, specializing their character formula to $q=n/2$ gives $[m]\mapsto(-1)^m$, with indicator $+1$.

The full classification combines Basu and Ghosh, §3.1, opening display and its explanation, pp. 7–8, with Robbin, §2, Definition 4 and Corollary 8, pp. 4–5, and Teleman, §2.5, Proposition 2.6, p. 4; no single source states it.
