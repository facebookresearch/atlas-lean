# Trace of a permutation followed by a diagonal tensor action

Let $k$ be an algebraically closed field of characteristic zero and $V$ a finite-dimensional $k$-vector space. Let $g\in\mathrm{GL}(V)$ and let $\sigma\in S_n$ act by permuting the factors of $V^{\otimes n}$. If $i_m$ is the number of cycles of length $m$ in $\sigma$, fixed points included, then

$$
\operatorname{tr}_{V^{\otimes n}}(g^{\otimes n}\sigma)
=\prod_{m\ge1}\operatorname{tr}_V(g^m)^{i_m}.
$$

## Expansion

Statement prerequisites:

- [Finite-dimensional vector space](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)
- [Diagonal action of the general linear group on tensor powers](gl-action.md)
- [Permutation action of the symmetric group on tensor powers](sym-action.md)
- [Character of a representation](../../finite-group-representations/characters-of-representations/representation-character.md)

## Sources

- P. Etingof et al., [*Introduction to Representation Theory*](https://math.mit.edu/~etingof/reprbook.pdf), authors’ book copy, §5.22, trace calculation preceding Theorem 5.22.1, p. 132.
