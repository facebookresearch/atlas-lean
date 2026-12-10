# On a class of size prime to the degree, an irreducible character vanishes or the element acts as a scalar

Let $G$ be a finite group and let $\rho_V$ be an irreducible representation of $G$ on a finite-dimensional complex vector space $V$: $V \ne 0$ and the only subspaces of $V$ stable under every $\rho_V(h)$ are $0$ and $V$. Let $\chi_V$ be its character, and let $C$ be a conjugacy class of $G$ such that $|C|$ and $\dim V$ are coprime. Then for every $g \in C$, either $\chi_V(g) = 0$ or $\rho_V(g) = c \cdot \mathrm{id}_V$ for some $c \in \mathbb{C}$.

## Depends on

- [Character of a representation](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md), for $\chi_V$
- [Conjugacy class](../../burnside-s-p-a-q-b-theorem/conj-class.md), for $C$
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md), for $\dim V$.

## Proof depends on

- [Character value as the sum of characteristic roots](../../burnside-s-p-a-q-b-theorem/character-eq-sum-roots.md), to write $\chi_V(g)$ as the sum of the $\dim V$ eigenvalues of $\rho_V(g)$
- [Number of characteristic roots of a representation matrix](../../burnside-s-p-a-q-b-theorem/charpoly-roots-card.md), for the number of summands, counted with multiplicity.
- [Eigenvalues of $\rho(g)$ are $|G|$-th roots of unity](../../../../RepresentationTheory/finite-group-representations/characters-of-representations/has-eigenvalue-pow-card-eq-one.md), so that these eigenvalues are roots of unity
- [Integrality of the normalized character value at a coprime class](../../burnside-s-p-a-q-b-theorem/char-div-deg-is-integral-of-coprime.md), for the Bézout step giving the integrality of $\chi_V(g)/\chi_V(1)$.
- [Character value at the identity](../../burnside-s-p-a-q-b-theorem/char-fun-one.md), for $\chi_V(1)=\dim V$.
- [An average of roots of unity that is an algebraic integer](average-of-roots-of-unity-that-is-an-algebraic-integer.md), applied to the eigenvalues of $\rho_V(g)$
- [Elements with a single eigenvalue act as scalars](../../burnside-s-p-a-q-b-theorem/eq-smul-one-of-all-roots-eq.md), for the case where all eigenvalues are equal

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, arXiv:0901.0827v5, <https://arxiv.org/abs/0901.0827v5>: Theorem 4.21, p. 52, and its proof, p. 53. Published as Student Mathematical Library 59, American Mathematical Society, 2011; numbering and pages here are those of the arXiv version.
