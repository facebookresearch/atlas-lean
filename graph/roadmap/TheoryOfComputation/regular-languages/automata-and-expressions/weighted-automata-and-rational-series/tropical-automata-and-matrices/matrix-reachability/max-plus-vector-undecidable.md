# Max-plus vector reachability is undecidable for two generators

No algorithm decides, given two square matrices $A_1,A_2$ of the same size over $\mathbb Z_{\max}$ and rows $\alpha,\eta$ of matching length, whether $\alpha A_w=\eta$ for some nonempty word $w$ in the two generators. There is a fixed positive matrix size for which the problem remains undecidable as the entries of the matrices and vectors vary.

## Depends on

- [Matrix, vector and scalar reachability](reachability-problems.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Undecidability of two-generator max-plus scalar reachability](max-plus-scalar-undecidable.md)
- [Reduction from scalar to vector reachability](scalar-to-vector.md)
- [Reduction to two generators](reduce-to-two-generators.md)

## Sources

- S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*, International Journal of Algebra and Computation 16(3), 603–627 (2006), [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows [arXiv:math/0310028v1](https://arxiv.org/abs/math/0310028v1); Theorem 3 and the fixed-dimension discussion immediately following it.
