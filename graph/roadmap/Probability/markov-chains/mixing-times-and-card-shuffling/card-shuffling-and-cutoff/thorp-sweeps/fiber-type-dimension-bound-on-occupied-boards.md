# Fiber-type dimension bound on occupied boards

Use the [signed spin types and fiber projections](signed-spin-types-and-fiber-projections.md) for finite sets $R,C$, an occupied board $W\subseteq R\times C$, and an integer $q\ge 1$. Choose a global type $D$ of size $|W|$. For every column $j$ require that the size of $H_j$ equal the number of occupied cells in column $j$, and for every row $i$ require the same size match for $K_i$ and row $i$. Then

$$
\dim_H\dim_K\le (|W|+1)^{(|R|+|C|)q(q-1)}.
$$

The dimensions on the left are products of the type-representation dimensions over the column and row fibers, not dimensions of the full signed tensor space.

## Depends on

- [Signed spin types and fiber projections](signed-spin-types-and-fiber-projections.md)

## Proof depends on

Apply the height-$q$ type-dimension estimate to each fiber, and use that its number of occupied cells is at most $|W|$. Multiply the resulting bounds over all columns and rows; their exponents add. This argument does not use the angle inequality.

## Sources

- [Final conjunct of the displayed statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L507-L533).
- [The fiber estimate and the last step of `OAI.SpinAngle.TypeAngle.one_sided_type_angle`](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/SpinAngle/TypeAngle.lean#L167-L237); [public record](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision fd4aeeb2), which we have not read; we have not checked the statement against a source.
