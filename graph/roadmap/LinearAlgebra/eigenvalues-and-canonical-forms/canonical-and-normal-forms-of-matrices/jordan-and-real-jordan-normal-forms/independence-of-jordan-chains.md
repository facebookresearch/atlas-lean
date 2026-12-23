# Independence of Jordan chains

Let $V$ be a left vector space over a division ring $K$ and let $T:V\to V$ be linear. For each $i$ in an arbitrary index set $I$, let $d_i$ be a nonnegative integer and let $v_{i,0},\ldots,v_{i,d_i}$ be vectors in $V$ satisfying

$$
T v_{i,0}=0,\qquad T v_{i,j+1}=v_{i,j}\quad(0\le j<d_i).
$$

If $(v_{i,0})_{i\in I}$ is linearly independent over $K$, then so is the whole family $(v_{i,j})_{i\in I,\,0\le j\le d_i}$, indexed by the pairs $(i,j)$. A chain with $d_i=0$ consists only of its initial vector.

## Sources

- ATLAS, `LinearMap.linearIndependent_of_jordanChains` in `MathlibExt.LinearAlgebra.JordanChainIndependence`.
