# No algebraic unit-incidence sequence has near-four-thirds growth

There are no sequences of nonempty finite planar point sets $X_i$ and real scales $t_i\ge1$, with $i$ ranging over the natural numbers, that have all of the following properties:

- $t_i\to\infty$ and both coordinates of every point of every $X_i$ are algebraic over $\mathbb{Q}$.
- For every real $\varepsilon>0$, eventually $|X_i|\le t_i^{3+\varepsilon}$.
- For every real $\varepsilon>0$, eventually there are at least $t_i^{4-\varepsilon}$ ordered pairs $(p,q)\in X_i\times X_i$ at distance $1$.

The two eventual bounds need hold only after a threshold that may depend on $\varepsilon$. This exclusion does not assume $|X_i|=t_i^3$.

## Depends on

- [Ordered and unordered unit-distance counts](../ordered-and-unordered-unit-distance-counts.md)

## Proof depends on

- The incidence extraction and diagonal choice in `IncidenceSequence.diagonal_sequence`, producing a sequence satisfying the fixed accuracy conditions as the accuracy goes to zero.
- The obstruction `IncidenceDiagonal.impossible` for the extracted sequence.

## Expansion

Separate the prerequisites of the diagonal extraction from those of the algebraic obstruction. The [folder roadmap](README.md#what-the-preprints-route-would-need) records how the preprint describes the height and rectangle steps; use the named Lean statements for the exact conditions of those steps.

## Sources

- The two consecutive proof steps in [the fixed Lean proof of the strict bound](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Main.lean#L129-L134) compose [the exact extraction hypotheses](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Sequence.lean#L192-L207) with [the obstruction](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/Geometry/UnitDistances/Main.lean#L116-L124). The exclusion means the composition of these two steps, without the additional assumptions used earlier in producing a candidate sequence.
