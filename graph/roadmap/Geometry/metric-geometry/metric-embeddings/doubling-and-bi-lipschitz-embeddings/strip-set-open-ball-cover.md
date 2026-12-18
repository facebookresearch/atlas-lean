# Intrinsic doubling bound for the strip construction

Let $S\subseteq\ell^2(\mathbb N;\mathbb R)$ be the strip construction with levels indexed from zero. For every $x\in S$ and real $r>0$, the open ball in $S$ of radius $r$ centered at $x$ is covered by at most $76800$ open balls of radius $r/2$ with centers in $S$.

## Depends on

- [The strip construction in the real sequence Hilbert space](strip-set-in-real-l2.md)
- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)

## Proof depends on

- [The strip construction in the real sequence Hilbert space](strip-set-in-real-l2.md)

## Expansion

The remaining steps are the finite coding of the two base coordinates, the count of nearby strip labels and the distance bound for points with matching codes. See `Doubling.lean`, `nearbyLabels_card`, `point_dist_lt_half` and `source_cover_of_label`.

## Sources

- [`Doubling.lean`, `constructedSet_cover`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/Doubling.lean#L258-L280).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).

## Related topics

- [A doubling subset of real ℓ² with no finite-dimensional bi-Lipschitz embedding](hilbert-subset-no-finite-dimensional-embedding.md)
