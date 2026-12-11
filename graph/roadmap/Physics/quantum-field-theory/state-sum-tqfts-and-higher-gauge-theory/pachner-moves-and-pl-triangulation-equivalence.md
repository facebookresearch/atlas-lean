# Pachner's theorem on bistellar moves and PL manifold equivalence

Two finite combinatorial triangulations of closed piecewise-linear (PL) $n$-manifolds are PL homeomorphic if and only if they are connected by a finite sequence of elementary bistellar (Pachner) moves.

Let $n \ge 1$ and let $\mathcal{T}$ be a finite combinatorial triangulation (a simplicial complex in which the link of every $m$-simplex is PL homeomorphic to the $(n - m - 1)$-sphere) of a closed $n$-manifold $M$. For an integer $k$ with $1 \le k \le n + 1$, suppose a subcomplex $A \subset \mathcal{T}$ is isomorphic to the star of a $(k-1)$-simplex inside $\partial \Delta^{n+1}$ (consisting of $n + 2 - k$ top-dimensional $n$-simplices sharing that interior $(k - 1)$-simplex) and its complementary boundary subcomplex $B = \partial \Delta^{n+1} \setminus \operatorname{int}(A)$ (consisting of $k$ top-dimensional $n$-simplices sharing an interior $(n + 1 - k)$-simplex) meets $\mathcal{T}$ only along $\partial A = \partial B$. Replacing $A$ by $B$ is an **elementary bistellar move** (or **Pachner move**) of type $(n + 2 - k) \to k$.

**Theorem (Pachner's bistellar-move theorem).** Two finite combinatorial triangulations $\mathcal{T}_1$ and $\mathcal{T}_2$ of closed PL $n$-manifolds are PL homeomorphic if and only if $\mathcal{T}_1$ can be transformed into $\mathcal{T}_2$ by a finite sequence of elementary bistellar moves (up to simplicial isomorphism).

In particular:

1. For $n = 2$, the generating moves are the $1\text{--}3$, $3\text{--}1$, and $2\text{--}2$ (edge flip) moves.
2. For $n = 3$, the generating moves are the $1\text{--}4$, $4\text{--}1$, $2\text{--}3$, and $3\text{--}2$ moves.
3. For $n = 4$, the generating moves are the $1\text{--}5$, $5\text{--}1$, $2\text{--}4$, $4\text{--}2$, and $3\text{--}3$ moves.

Consequently, a quantity defined on combinatorial triangulations of closed $n$-manifolds is a PL topological invariant if and only if it is invariant under each generating Pachner move in dimension $n$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [U. Pachner, *P.L. homeomorphic manifolds are equivalent by elementary shellings*, European J. Combin. 12 (1991), 129–145, Theorem 1](https://doi.org/10.1016/s0195-6698(13)80080-7)
