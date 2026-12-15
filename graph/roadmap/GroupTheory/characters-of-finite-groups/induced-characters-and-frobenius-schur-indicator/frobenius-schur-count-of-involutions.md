# Frobenius–Schur count of the elements of order at most 2

Let $G$ be a finite group. Then the number of elements $g \in G$ with $g^2 = 1$ equals

$$
\sum_{V} \dim(V)\, \mathrm{FS}(V),
$$

the sum over a set of representatives $V$ of the isomorphism classes of irreducible finite-dimensional complex representations of $G$: the total dimension of the irreducible representations of real type minus that of those of quaternionic type. In particular, if every irreducible complex representation of $G$ is of real type, the number of such elements is the sum of the dimensions of the irreducible representations.

## Depends on

- [Frobenius–Schur indicator](frobenius-schur-indicator.md), for $\mathrm{FS}(V)$
- [Isomorphism classes of simple representations](../burnside-s-p-a-q-b-theorem/irr.md), for the isomorphism classes of irreducible representations

## Proof depends on

- [The Frobenius–Schur indicator as an average of character values at squares](frobenius-schur-indicator-as-an-average-over-squares.md), for $\mathrm{FS}(V) = |G|^{-1} \sum_g \chi_V(g^2)$
- [Column orthogonality at the identity](../burnside-s-p-a-q-b-theorem/regular-character-vanishes.md), for $\sum_V \dim(V) \chi_V(x) = 0$ when $x \ne 1$, applied to $x = g^2$
- [Sum of squared degrees](../burnside-s-p-a-q-b-theorem/sum-deg-sq.md), for the value $|G|$ of that sum at $x = 1$

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, *Introduction to representation theory*, version of January 10, 2011, <https://math.mit.edu/~etingof/replect.pdf>, Theorem 4.4 and Corollary 4.5, pp. 47–48. (not read; unverified)
