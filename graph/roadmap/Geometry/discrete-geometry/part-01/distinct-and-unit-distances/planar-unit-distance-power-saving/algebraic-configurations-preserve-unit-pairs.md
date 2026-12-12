# Algebraic configurations preserve a lower bound on unit pairs

For every finite subset $X$ of the Euclidean plane there is a finite set $Y$ with $|Y|=|X|$ such that both coordinates of every point of $Y$ are algebraic over $\mathbb{Q}$ and $Y$ has at least as many unordered unit-distance pairs as $X$. This includes $X=\varnothing$. The conclusion does not forbid new unit pairs.

## Depends on

- [Number of unit distances](../unit-dist-num.md)

## Proof depends on

- Simultaneous algebraic approximation of a finite labelled planar configuration: the approximation in `PrimitiveChart.algebraic_planar_specialization` is injective and preserves the pairs originally at distance $1$.
- An injection on labelled points preserving the original unit pairs induces an injection on those unordered pairs.

## Sources

- [Fixed Lean source](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Basic.lean#L644-L709), `OAI.PlanarUnitDistances.algebraic_set_specialization` and the two steps it uses.
