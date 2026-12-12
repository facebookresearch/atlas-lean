# Max-plus scalar reachability is undecidable for two generators

No algorithm decides, given two square matrices $A_1,A_2$ of the same size over $\mathbb Z_{\max}$, a row $\alpha$, a column $\beta$, and $\gamma\in\mathbb Z_{\max}$, whether $\alpha A_w\beta=\gamma$ for some nonempty word $w$ in the two generators. There is a fixed positive matrix size for which the problem remains undecidable as the entries of the matrices and vectors and the target vary.

## Depends on

- [Matrix, vector and scalar reachability](reachability-problems.md)
- [Decidability by multi-stack machines](../../../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)
- [Weighted automata over a semiring](../../weighted-automata-over-a-semiring.md)

## Proof depends on

- [Davis–Putnam–Robinson–Matiyasevich theorem](../../../../../undecidable-problems/diophantine-sets-and-hilbert-s-tenth-problem/dprm-theorem.md)
- The construction and binary alphabet encoding in Krob’s proof, as used in §2.5 of the source.

## Sources

- S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*, International Journal of Algebra and Computation 16(3), 603–627 (2006), [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows [arXiv:math/0310028v1](https://arxiv.org/abs/math/0310028v1); Theorem 2, §2.5 and the fixed-dimension discussion after Theorem 3; the scalar result is extracted there from Krob’s proof, not from the statement of the equality theorem.
