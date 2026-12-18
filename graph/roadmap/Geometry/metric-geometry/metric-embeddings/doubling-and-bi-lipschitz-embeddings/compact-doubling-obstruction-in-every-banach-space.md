# A uniform compact doubling obstruction in every infinite-dimensional real Banach space

There exists a nonnegative integer $L$ such that for **every** infinite-dimensional real Banach space $B$ there is a compact, intrinsically $L$-doubling subset $K\subseteq B$ with the following property.

For every finite-dimensional real normed space $E$, including dimension zero, no map $f:K\to E$ satisfies the following inequalities for any choice of real numbers $a>0$ and $D\ge 1$:

$$
a\|x-y\|_B\le\|f(x)-f(y)\|_E\le Da\|x-y\|_B\qquad(x,y\in K).
$$

Here $B$ is complete in its norm metric. The same $K$ excludes all the targets and all finite distortion bounds, and $L$ is independent of $B$.

## Depends on

- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Proof depends on

- [Intrinsic doubling bound for the strip construction](strip-set-open-ball-cover.md)
- [Finite obstructions in the strip construction](finite-obstructions-in-the-strip-set.md)
- [Placement in a small doubling cluster](placement-in-a-small-cluster.md)
- [Compactness and doubling for dyadic clusters](doubling-for-dyadic-clusters.md)
- [Transfer of an embedding to a Euclidean target of the same dimension](transfer-to-a-euclidean-target.md)

## Sources

- [`CompactBanach.lean`, `main`, statement and proof](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/CompactBanach.lean#L20-L90).
- [`CompactModel.lean`, the covering and embedding conventions](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/CompactModel.lean#L8-L17).
- [The reference statement](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.lean#L25-L31) and the [verification configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).

## Related topics

- [A doubling subset of real ℓ² with no finite-dimensional bi-Lipschitz embedding](hilbert-subset-no-finite-dimensional-embedding.md)
