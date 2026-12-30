# Distinct-position 3SUM on the restricted word RAM

Let $n,\kappa\in\mathbb N$. After the size word $n$ the input consists of the
$n$ consecutive entries of a list $x$ of integers, each of absolute value at
most $n^\kappa$. Accept exactly when there are three pairwise distinct list
positions $i,j,k$ with

$$
x_i+x_j+x_k=0.
$$

Equal values in different positions are allowed. A list of length less than
three is rejected.

## Depends on

- [Restricted integer word RAM](restricted-integer-word-ram.md)

## Sources

- ATLAS, *Integer problems on the restricted word RAM*, paragraph 1, revision `98eed09c7e59`.
- Problem: Josh Alman and Virginia Vassilevska Williams, [*Truly Subquadratic 3SUM and Truly Subcubic APSP via Triangles in Sparse Lopsided Graphs*](https://arxiv.org/abs/2610.06783v1), unrefereed preprint (2026), §3.4 (not read; unverified).
- List layout and decision rule: anthropics/formal-math at `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, [`ThreeSum`, `3sum-apsp/EndStatement.lean`, lines 69–137](https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/3sum-apsp/EndStatement.lean#L69-L137) (not read; unverified).
