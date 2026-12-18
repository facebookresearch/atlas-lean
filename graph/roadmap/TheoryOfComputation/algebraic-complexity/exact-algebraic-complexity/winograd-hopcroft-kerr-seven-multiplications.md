# Winograd and Hopcroft–Kerr: 2×2 matrix multiplication needs seven multiplications

Winograd and Hopcroft–Kerr proved that two by two matrix multiplication needs seven multiplications, so Strassen's algorithm is optimal and the tensor rank of the 2×2 product is seven.

**Theorem (Winograd, 1971; Hopcroft–Kerr, 1971).** Over any field, every bilinear algorithm computing the product $XY$ of two $2 \times 2$ matrices uses at least $7$ multiplications; equivalently, the tensor rank of $\langle 2, 2, 2 \rangle$ is exactly $7$.

## Expansion

Strassen's algorithm gives rank at most $7$. For the lower bound, a bilinear algorithm with $6$ products would express the four entries of $XY$ as linear combinations of $6$ products of linear forms in $X$ and in $Y$; Hopcroft and Kerr show by a case analysis on the linear forms in $X$ that some substitution kills a product while keeping a structured $2 \times 2$ product that requires the remaining number of multiplications. Winograd's argument works with the rank of the space of bilinear forms spanned by the entries.

Key unstated prerequisites needed before this node is ready for formalization:

- Bilinear algorithms and their correspondence with tensor decompositions.
- Strassen's seven-multiplication algorithm for $2 \times 2$ matrices.

## Depends on

- [Multiplications of Strassen's program](../../../ComputerScience/algebraic-and-numerical-algorithms/strassen-algorithm/mul-count-strassen-program.md)

## Proof depends on

- [Multiplications of Strassen's program](../../../ComputerScience/algebraic-and-numerical-algorithms/strassen-algorithm/mul-count-strassen-program.md)

## Sources

- J. E. Hopcroft and L. R. Kerr, "On minimizing the number of multiplications necessary for matrix multiplication", SIAM Journal on Applied Mathematics 20(1) (1971), 30–36, [doi:10.1137/0120004](https://doi.org/10.1137/0120004) (main theorem, stated in the abstract and Section 1); S. Winograd, "On multiplication of 2×2 matrices", Linear Algebra and its Applications 4(4) (1971), 381–388, [doi:10.1016/0024-3795(71)90009-7](https://doi.org/10.1016/0024-3795%2871%2990009-7).
