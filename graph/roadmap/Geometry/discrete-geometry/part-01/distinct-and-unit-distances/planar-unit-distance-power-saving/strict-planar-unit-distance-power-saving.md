# A strict power saving for planar unit distances

Let $u(n)$ be the maximum number of unordered pairs of points at distance exactly $1$ in an $n$-point subset of the Euclidean plane. There exist real constants $C>0$ and $1\le\beta<4/3$ such that

$$
u(n)\le C n^\beta\qquad\text{for every natural number } n.
$$

The same constants apply to every size, including $0$ and $1$. The assertion gives an exponent gap, not just a better constant in the classical $n^{4/3}$ bound. It does not assert the stronger $n^{1+o(1)}$ conjecture; see [the superlinear lower bound](../erdos-unit-distance-conjecture-false.md).

## Depends on

- [The extremal unit-distance count is attained](extremal-unit-distance-count-is-attained.md)

## Proof depends on

- [Failure of a strict saving gives a dense algebraic sequence](failure-of-unit-distance-saving-gives-dense-sequence.md)
- [No algebraic unit-incidence sequence has near-four-thirds growth](no-near-four-thirds-unit-incidence-sequence.md)

## Sources

- [Fixed Lean proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Main.lean#L129-L134), `OAI.PlanarUnitDistances.main`, with [the model of the Euclidean plane, unordered count, and supremum](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Basic.lean#L7-L20). The [public comparator job](https://github.com/carlostoledo1891/cert-machine/actions/runs/38019899278/job/114118556258) checks the solution against the fixed Lean statement for `PlanarUnitDistances`; its result is recorded in the [fixed certificate report](https://github.com/carlostoledo1891/cert-machine/blob/546c8f3be4e4b2a53ebeb2ddb458b9dac0890af2/certs/openai-math-kernel.json).
