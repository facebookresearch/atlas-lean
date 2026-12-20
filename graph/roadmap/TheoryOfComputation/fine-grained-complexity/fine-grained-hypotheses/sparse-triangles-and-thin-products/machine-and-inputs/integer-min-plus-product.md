# Integer min-plus product on the restricted word RAM

Let $n,\kappa\in\mathbb N$. After the size word $n$ come two $n\times n$
integer matrices $A$ and $B$, first all of $A$ and then all of $B$, each in
row-major order. Every input entry has absolute value at most $n^\kappa$.

Accept and write an $n\times n$ integer matrix $D$ in row-major order
immediately after the input. Its required entries are

$$
D_{ij}=\min_{0\le k<n}(A_{ik}+B_{kj})\qquad (0\le i,j<n).
$$

The formula uses ordinary integer addition. At $n=0$ there are no output
cells and no minimum to evaluate.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)
- [Row-major packing of a square matrix](../../../../../ComputerScience/cryptography/privacy-preserving-machine-learning/row-major.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 2, revision `98eed09c7e59`.
- Matrix operation: `Cslib.Algorithms.Lean.Matrix.minPlusProduct_apply` in `library/CSLibExt/Algorithms/Lean/Graph/ShortestPath/NegativeTriangleMinPlus.lean`, lines 70–78 at `98eed09c7e59`, with integer entries viewed as finite extended integers.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §3.4 (not read; unverified).
- Layout and output: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`MinPlusProduct`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
