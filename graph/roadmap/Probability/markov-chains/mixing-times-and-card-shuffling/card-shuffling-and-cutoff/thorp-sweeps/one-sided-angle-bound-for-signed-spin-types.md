# One-sided angle bound for signed spin types

Use the [signed spin types and fiber projections](signed-spin-types-and-fiber-projections.md) for finite sets $R,C$, an occupied board $W\subseteq R\times C$, and an integer $q\ge 1$. Choose a global type $D$ of size $|W|$. For every column $j$ require that the size of $H_j$ equal the number of occupied cells in column $j$, and for every row $i$ require the same size match for $K_i$ and row $i$.

Put $M=|C|$ and let $b_i=M-|\{j:(i,j)\in W\}|$ count the missing cells in row $i$. The missing-cell factor is

$$
\varphi=\prod_{i:b_i<M}\left(\frac{M}{M-b_i}\right)^{M-b_i},
$$

with factor one for an empty row. Then

$$
\|P_H P_K P_D\|_{2\to2}^2
\le \min\!\left(1,e^{E_H+E_K-E_D}\dim_H\dim_K\,\varphi\right)
\le \min\!\left(1,e^{E_H+E_K-E_D+|R||C|-|W|}\dim_H\dim_K\right).
$$

Here $\|\cdot\|_{2\to2}$ is the operator norm for the tensor-space Hilbert norm. The product is column projection times row projection times global projection, so the global projection acts first.

## Depends on

- [Signed spin types and fiber projections](signed-spin-types-and-fiber-projections.md)

## Proof depends on

The first inequality combines the occupied-board compression for the signed type projections with the density-mixture estimate for three projections. The proof treats the case with no columns separately. The second inequality uses the missing-cell product estimate with exponent $|R||C|-|W|$ and the nonnegativity of the exponential and the dimension factors multiplying it.

## Sources

- [Displayed missing-cell factor](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L404-L418) and [first two conjuncts of the displayed statement](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L507-L533).
- [`OAI.SpinAngle.TypeAngle.one_sided_type_angle`, the separate proof](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/OAI/RepresentationTheory/SpinAngle/TypeAngle.lean#L189-L237). [Public record](https://github.com/carlostoledo1891/cert-machine/blob/9814e4c06281e34a113ce853d7d99ccce160b750/certs/openai-math-kernel.json). A separate strict comparison reports a difference in `missingInRow` between the challenge's definition and the displayed one.
- Further context: [Signed tensor densities and diagram budgets for the Thorp shuffle](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Signed-tensor-densities-and-diagram-budgets-for-coordinate-sweeps-September-26-2026/paper.pdf).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
