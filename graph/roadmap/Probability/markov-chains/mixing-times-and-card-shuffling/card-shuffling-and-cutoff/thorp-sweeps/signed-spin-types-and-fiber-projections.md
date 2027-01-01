# Signed spin types and fiber projections

Let $q\ge 1$ be an integer, let $R,C$ be finite sets, and let $W\subseteq R\times C$ be the occupied cells of a board. On

$$
(\mathbb C^q\oplus\mathbb C^q)^{\otimes W}
$$

use the action of $U(q)\times U(q)$ that acts independently on the two summands and uses that same block action in every cell.

A type $D=(D_e,D_o)$ consists of two Young diagrams, each of height at most $q$. For either diagram, color each cell by its row index. Column-alternate the corresponding basis tensor in the tensor product of copies of $\mathbb C^q$ indexed by that diagram's cells. The polynomial representation is the span of the orbit of this alternating tensor under the action of a single $U(q)$ acting on every cell. The type representation is the external tensor product of the two polynomial representations, with the first and second unitary factors acting on the even and odd carriers respectively.

Write $s_D$ for the total number of cells of the two diagrams and $\dim_D$ for the dimension of their type representation. Its entropy is

$$
E_D=s_D\log s_D-\sum_a a\log a,
$$

where the sum runs over the row lengths of both diagrams and $0\log 0=0$. Write $P_D$ for the orthogonal projection onto the span of the images of intertwiners from the type representation into the signed tensor action.

For each column $j\in C$ choose a type $H_j$, and for each row $i\in R$ a type $K_i$. Regroup the occupied tensor factors by columns to form $P_H$ as the tensor product of the column type projections, and by rows to form $P_K$ as the tensor product of the row type projections. In both cases transport the operator back to the tensor space indexed by $W$. Write $E_H=\sum_j E_{H_j}$ and $E_K=\sum_i E_{K_i}$, and $\dim_H=\prod_j\dim_{H_j}$ and $\dim_K=\prod_i\dim_{K_i}$.

## Sources

- [Column alternation, row coloring and the polynomial carrier](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L216-L266).
- [Signed tensor action, entropy and isotypic projections](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L280-L400); [fiber regrouping and type labels](https://github.com/openai/math/blob/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/lean/ComparatorChallenges/SpinAngle.lean#L422-L497).
- [Published formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/238.md), context for the signed types.
- The only source given for this statement is OpenAI's published material (the openai/math repository at revisions 3344da59 and fd4aeeb2), which we have not read; we have not checked the statement against a source.
