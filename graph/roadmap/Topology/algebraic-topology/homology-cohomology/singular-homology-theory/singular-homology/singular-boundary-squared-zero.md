# The singular boundary homomorphisms of a topological space satisfy $\partial_n \circ \partial_{n+1} = 0$

Let $X$ be a topological space, and let $\partial_n\colon C_n(X) \to C_{n-1}(X)$ be the singular boundary homomorphisms on the singular chain groups of $X$. Then $\partial_n \circ \partial_{n+1} = 0$ for every integer $n$.

## Proof sketch

It suffices to check on a singular $(n+1)$-simplex $\sigma$. Expanding $\partial_n \partial_{n+1} \sigma$, each term is $\pm\sigma$ restricted to the face obtained by deleting two vertices $v_i, v_j$ with $i < j$. Since the order-preserving identifications of faces of the standard simplex compose to the order-preserving identification, this face arises once by deleting $v_i$ and then $v_j$, with sign $(-1)^i(-1)^{j-1}$, and once by deleting $v_j$ and then $v_i$, with sign $(-1)^j(-1)^i$. The two terms cancel.

## Expansion

A good expansion of this node links each result it uses: Standard $n$-simplex $\Delta^n = [v_0, \dots, v_n]$, its faces, and the order-preserving linear identifications of faces with $\Delta^{n-1}$.

## Depends on

- [Singular chain complex functor](../singular-chain-complex-functor.md)
- [Topological space](../../../../topological-spaces/topological-space.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002.
