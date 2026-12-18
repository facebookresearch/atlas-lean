# Finite obstructions in the strip construction

Let $S\subseteq\ell^2(\mathbb N;\mathbb R)$ be the strip construction, with its inherited metric. For each integer $k\ge 0$ and each real $A\ge 1$ there is a finite subset $F\subseteq S$ with at least two points for which no map $f:F\to\mathbb R^k$ and real scale $a>0$ satisfy

$$
a\|x-y\|_2\le\|f(x)-f(y)\|_2\le Aa\|x-y\|_2\qquad(x,y\in F).
$$

The target has its Euclidean norm, including the one-point space for $k=0$.

## Depends on

- [The strip construction in the real sequence Hilbert space](strip-set-in-real-l2.md)
- [Distortion of a metric embedding and the Euclidean dimension-reduction function](../../../../ComputerScience/randomized-algorithms/sketching-streaming-and-sublinear-algorithms/johnson-lindenstrauss-optimality-and-metric-embeddings/bi-lipschitz-distortion-of-metric-embeddings.md)

## Proof depends on

- [Tychonoff's theorem](../../../../Topology/compactness/tychonoff-theorem.md)
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md)

## Expansion

Two separate ingredients are the obstruction for the specific strip set at arbitrary positive scale and the compactness argument passing from uniform bounds on all finite subsets to a map on the entire space. The former uses the separated families of `Crossings.lean` and the packing bound in `Doubling.lean`.

## Sources

- [`FiniteWitness.lean`, `finite_witness` and `finite_witness_card`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/FiniteWitness.lean#L11-L40).
- [`FiniteCompactness.lean`, `normalized_embedding_of_finite` and `finite_witness_of_no_embedding`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/FiniteCompactness.lean#L9-L89).
- [`Main.lean`, `no_scaled_embedding` for this particular set](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/Main.lean#L15-L47).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).

## Related topics

- [A doubling subset of real ℓ² with no finite-dimensional bi-Lipschitz embedding](hilbert-subset-no-finite-dimensional-embedding.md)
