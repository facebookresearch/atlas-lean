# Iteration of intrinsic open-ball covers

Let $K$ be an intrinsically $L$-doubling subset of a metric space, where $L$ is a nonnegative integer. For each $x\in K$, real $r>0$ and integer $n\ge 0$, the open ball in $K$ centered at $x$ of radius $r$ can be covered by at most $L^n$ open balls of radius $r/2^n$ with centers in $K$. The convention is $L^0=1$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)

## Proof depends on

- [Intrinsic doubling with an open-ball cover bound](intrinsic-open-ball-doubling.md)

## Sources

- [`IntrinsicCovers.lean`, `ambient_iterated_cover`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Geometry/DoublingHilbert/IntrinsicCovers.lean#L40-L72).
- [Verification configuration for the compact embedding obstruction](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/CompactBanach.json#L1-L14).
