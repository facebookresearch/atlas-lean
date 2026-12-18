# Linear placement of finitely many strip points

Let $B$ be an infinite-dimensional real normed space and let $F$ be any finite subset of the strip set $S\subseteq H=\ell^2(\mathbb N;\mathbb R)$. There is a real linear map $T:H\to B$ such that for all $x,y\in F$,

$$
\frac{1}{6}\|x-y\|_2\le\|Tx-Ty\|_B\le 6\|x-y\|_2.
$$

There is no completeness hypothesis on $B$. The bounds apply only on $F$, which may be empty; continuity of $T$ is not required.

## Depends on

- [The strip construction in the real sequence Hilbert space](strip-set-in-real-l2.md)
- [Normed vector space](../../../../Analysis/banach-spaces/normed-spaces/normed-space.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)

## Proof depends on

- [Auerbach's theorem](../../../../Analysis/banach-spaces/geometry-of-banach-spaces/auerbach-bases/exists-auerbach-basis.md)

## Expansion

The construction uses a common finite coordinate support, vectors with bounded coordinate functionals in the target, and estimates for the sparse displacements. The intermediate bounds are in `CoordinateSupport.lean`, `CoordinateMap.lean` and `SparseCoordinates.lean`.

## Sources

- [`FinitePlacement.lean`, `finite_placement`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/FinitePlacement.lean#L34-L59).
- [`Auerbach.lean`, `exists_auerbach_vectors`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/Auerbach.lean#L70-L94).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
