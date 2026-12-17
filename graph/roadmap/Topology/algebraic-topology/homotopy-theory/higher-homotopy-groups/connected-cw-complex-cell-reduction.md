# An $(n-1)$-connected CW complex is homotopy equivalent to a CW complex with a single $0$-cell and no cells of dimensions $1$ through $n-1$

Let $n \ge 1$ and let $X$ be an $(n-1)$-connected CW complex: $X$ is nonempty and path-connected, and $\pi_i(X, x_0) = 0$ for $1 \le i \le n-1$ and every $x_0 \in X$. Then $X$ is homotopy equivalent to a CW complex $Z$ that has exactly one $0$-cell and no cells of dimension $k$ for any $1 \le k \le n-1$.

## Proof sketch

Choose a $0$-cell $x_0$ of $X$. Since $X$ is path-connected, the long exact sequence of homotopy groups of the pair $(X, x_0)$ identifies $\pi_i(X, x_0, x_0)$ with $\pi_i(X, x_0) = 0$ for $1 \le i \le n-1$, so the CW pair $(X, x_0)$ is $(n-1)$-connected. Replacing an $(n-1)$-connected CW pair by one with high relative cells gives a CW pair $(Z, x_0)$, homotopy equivalent to $(X, x_0)$ rel $x_0$, in which every cell other than $x_0$ has dimension at least $n$. In particular $Z \simeq X$, $x_0$ is the only $0$-cell of $Z$, and $Z$ has no cells of dimensions $1, \dots, n-1$.

## Depends on

- [CW complexes](../cw-complex.md)
- [n-connected space: a nonempty space X with π_i(X, x_0) = 0 for 0 ≤ i ≤ n and every basepoint x_0](n-connected-space.md)

## Proof depends on

- [Long exact sequence of homotopy groups of a pair](homotopy-les-pair.md)
- [n-connected pair of spaces](n-connected-pair.md)
- [Replacing an $n$-connected CW pair by high-dimensional relative cells](cw-cell-reduction/n-connected-cw-pair-high-cells-replacement.md)

## Expansion

- Define homotopy equivalence of topological spaces (used without definition in Hatcher, *Algebraic Topology*, Section 4.1, Proposition 4.15, pp. 353–354).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
