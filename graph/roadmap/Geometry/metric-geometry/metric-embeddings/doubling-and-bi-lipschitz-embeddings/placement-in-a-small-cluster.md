# Placement in a small doubling cluster

Let $B$ be an infinite-dimensional real normed space. Suppose the strip set $S\subseteq\ell^2(\mathbb N;\mathbb R)$ is intrinsically $76800$-doubling. For every finite $F\subseteq S$, every $v\in B$ and every real $r>0$, there are a map $f:F\to B$ and a real $a>0$ such that $f(F)$ is intrinsically $76800^8$-doubling and

$$
\|f(x)-rv\|_B\le r/100\qquad (x\in F),
$$

$$
a\|x-y\|_2\le\|f(x)-f(y)\|_B\le36a\|x-y\|_2\qquad (x,y\in F).
$$

The set $F$ may be empty. The vector $v$ need not have norm one.

## Depends on

- [The strip construction in the real sequence Hilbert space](strip-set-in-real-l2.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Proof depends on

- [Linear placement of finitely many strip points](finite-linear-placement-of-strip-points.md)
- [Covering an image with distortion at most 36](intrinsic-covers-under-distortion-thirty-six.md)

## Sources

- [`ClusterPlacement.lean`, `cluster_placement`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/ClusterPlacement.lean#L14-L63).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
