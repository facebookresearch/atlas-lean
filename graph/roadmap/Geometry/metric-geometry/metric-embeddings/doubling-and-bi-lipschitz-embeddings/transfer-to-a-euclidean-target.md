# Transfer of an embedding to a Euclidean target of the same dimension

Let $(X,d)$ be a metric space, let $E$ be a finite-dimensional real normed space and set $k=\dim_{\mathbb R}E$. Suppose $f:X\to E$ and real constants $a>0$ and $D\ge 1$ satisfy

$$
a\,d(x,y)\le\|f(x)-f(y)\|_E\le Da\,d(x,y)\qquad(x,y\in X).
$$

Then some map $g:X\to\mathbb R^k$ and real constants $b>0$ and $A\ge 1$ satisfy

$$
b\,d(x,y)\le\|g(x)-g(y)\|_2\le Ab\,d(x,y)\qquad(x,y\in X).
$$

The scale and distortion bound may change. The empty space $X$ and dimension $k=0$ are allowed.

## Depends on

- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Dimension of a finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimension.md)

## Proof depends on

- [Euclidean coordinates on a finite-dimensional real topological vector space](euclidean-coordinates-on-a-finite-dimensional-space.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Two norms generate the same topology if and only if they are equivalent](../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/equivalent-norms-generate-the-same-topology.md)

## Sources

- [`FiniteTargets.lean`, `euclidean_embedding_of_finite_dimensional`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/FiniteTargets.lean#L12-L53).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
