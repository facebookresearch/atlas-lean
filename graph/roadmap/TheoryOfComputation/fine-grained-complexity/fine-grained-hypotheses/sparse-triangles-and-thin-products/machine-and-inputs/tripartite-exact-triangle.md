# Tripartite Exact Triangle on the restricted word RAM

Let $n,\kappa\in\mathbb N$. The size word $n$ is followed by three $n\times n$
integer matrices $A,B,C$, in that order, each packed by rows. Every entry has
absolute value at most $n^\kappa$. Rows and columns index three labelled parts:
$A$ joins the first to the second, $B$ the second to the third, and $C$ the
first to the third. All entries are weights, including zeros.

Accept exactly when there are indices $i,j,k$, one in each part, with

$$
A_{ij}+B_{jk}+C_{ik}=0.
$$

The [row-major packing](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major-apply.md)
places entry $(i,j)$ at offset $ni+j$ within its matrix, counting from zero.
The three indices of a triangle may have the same numerical value. For $n=0$
there is no such triple.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 1, revision `98eed09c7e59`.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §3.2 (not read; unverified).
- Layout and decision rule: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`ExactTriangle`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
