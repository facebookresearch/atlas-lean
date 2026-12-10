# A nontrivial irreducible character of degree prime to $p$ that is nonzero on a class of $p$-power size

Let $G$ be a finite group, let $p$ be a prime, and let $C$ be a conjugacy class of $G$ with $|C| = p^k$ for some integer $k > 0$. Let $g \in C$. Then there is an irreducible representation $V$ of $G$ on a finite-dimensional complex vector space, not isomorphic to the trivial representation, such that $p$ does not divide $\dim V$ and $\chi_V(g) \ne 0$, where $\chi_V$ is the character of $V$. Here a representation on $V$ is irreducible when $V \ne 0$ and the only subspaces of $V$ stable under $G$ are $0$ and $V$.

## Depends on

- [Conjugacy class](../../burnside-s-p-a-q-b-theorem/conj-class.md), for $C$
- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for $\chi_V$
- [The trivial irreducible class](../../burnside-s-p-a-q-b-theorem/triv.md), for the trivial representation
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for $\dim V$.
- [Prime number](../../../../NumberTheory/primes-primality/prime-number.md), for $p$.

## Proof depends on

- [Column orthogonality at the identity](../../burnside-s-p-a-q-b-theorem/regular-character-vanishes.md), for $\sum_V \dim V\,\chi_V(g) = 0$ over the irreducible representations up to isomorphism, as $g \ne 1$
- [Character value at the identity](../../burnside-s-p-a-q-b-theorem/char-fun-one.md), for $\chi_V(1)=\dim V$.
- [Character of the trivial representation](../../burnside-s-p-a-q-b-theorem/char-fun-triv.md), for the term $1$ of the trivial representation in that sum
- [Character values are algebraic integers](../../burnside-s-p-a-q-b-theorem/character-is-integral.md), so that the terms with $p \mid \dim V$ add up to $p$ times an algebraic integer
- [The elements integral over a commutative ring form a subalgebra](../../../../RingTheory/integral-extensions/algebraic-integers-ring.md), for that sum of algebraic integers
- [An algebraic integer cannot solve $1 + p\beta = 0$ for a prime $p$](../../burnside-s-p-a-q-b-theorem/false-of-one-add-prime-mul-is-integral.md), so that the remaining terms cannot all vanish

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Lemma 4.24 and its proof, p. 53, in the setting of Theorem 4.23 (p. 53). Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version.
