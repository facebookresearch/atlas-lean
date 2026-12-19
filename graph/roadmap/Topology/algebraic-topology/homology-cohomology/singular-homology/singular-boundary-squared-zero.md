# The singular boundary homomorphisms of a topological space satisfy $\partial_n \circ \partial_{n+1} = 0$

Let $X$ be a topological space, and let $\partial_n\colon C_n(X) \to C_{n-1}(X)$ be the singular boundary homomorphisms on the singular chain groups of $X$. Then $\partial_n \circ \partial_{n+1} = 0$ for every integer $n$.

## Proof sketch

It suffices to check on a singular $(n+1)$-simplex $\sigma$. Expanding $\partial_n \partial_{n+1} \sigma$, each term is $\pm\sigma$ restricted to the face obtained by deleting two vertices $v_i, v_j$ with $i < j$. Since the order-preserving identifications of faces of the standard simplex compose to the order-preserving identification, this face arises once by deleting $v_i$ and then $v_j$, with sign $(-1)^i(-1)^{j-1}$, and once by deleting $v_j$ and then $v_i$, with sign $(-1)^j(-1)^i$. The two terms cancel.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Topological space](../../../topological-spaces/topological-space.md)

## Proof depends on

- [Standard simplex](../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md)

## Expansion

- Define the standard $n$-simplex $\Delta^n$ as the [standard simplex](../../../../Analysis/convex-analysis-and-variations/convexity-constrained-optimization-and-stability/simplex.md) on $n+1$ points, its vertices $v_0, \dots, v_n$ (the standard basis vectors), the ordered simplex $[w_0, \dots, w_m]$ spanned by points of $\Delta^n$, and the faces $[v_0, \dots, \hat v_i, \dots, v_n]$ (Hatcher, §2.1, pp. 103–105).
- Define the identification of the $i$-th face of $\Delta^n$ with $\Delta^{n-1}$ as the unique linear map $\Delta^{n-1} \to [v_0, \dots, \hat v_i, \dots, v_n]$ sending the vertices to $v_0, \dots, \hat v_i, \dots, v_n$ in order (Hatcher, §2.1, p. 105).

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
