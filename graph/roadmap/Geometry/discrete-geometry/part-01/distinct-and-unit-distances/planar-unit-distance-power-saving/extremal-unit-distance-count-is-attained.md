# The extremal unit-distance count is attained

For a finite subset $X$ of the Euclidean plane, write $u(X)$ for its number of unordered pairs of points at distance $1$. For each natural number $n$, let $u(n)$ be the supremum of $u(X)$ over all such sets of size $n$. Some $n$-point set realizes $u(n)$, and every $n$-point set has at most $u(n)$ unit pairs. In particular $u(0)=u(1)=0$.

## Depends on

- [Number of unit distances](../unit-dist-num.md)

## Proof depends on

- Finite sets of every natural cardinality in the Euclidean plane.
- [The elementary bound on the number of unit pairs](../unit-dist-num-le-choose-two.md) bounds the set of attainable natural numbers. The cited Lean proof uses the weaker bound $n^2$.

## Sources

- [Fixed Lean source](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Basic.lean#L7-L71): `OAI.PlanarUnitDistances.u` defines the supremum; `exists_maximizer`, `unitPairCount_le_u`, `u_zero`, and `u_one` give the assertions above.
