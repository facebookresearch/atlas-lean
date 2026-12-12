# Matrix, vector and scalar reachability over a semiring

Let $S$ be a semiring, $n,r\geq 1$, and $A_1,\ldots,A_r$ square matrices of size $n$ over $S$. A product always has a nonempty index word: $A_w=A_{i_1}\cdots A_{i_k}$ for $k\geq 1$ and $1\leq i_j\leq r$.

- **Matrix reachability** asks whether there is a word $w$ such that $A_w=M$, for a given $n\times n$ target matrix $M$.
- **Vector reachability** asks whether there is a word $w$ such that $\alpha A_w=\eta$, for given rows $\alpha,\eta$ of length $n$.
- **Scalar reachability** asks whether there is a word $w$ such that $\alpha A_w\beta=\gamma$, for a given row $\alpha$, column $\beta$ of length $n$, and scalar $\gamma\in S$.

Write $\operatorname{MReach}(r,n)$, $\operatorname{VReach}(r,n)$ and $\operatorname{SReach}(r,n)$ for the problems with these fixed numbers of generators and dimensions. The dimension is part of the input if the $n$ is omitted. *Mortality* means matrix reachability with the zero matrix as the target.

For the integer max-plus semiring $\mathbb Z_{\max}=\mathbb Z\cup\{-\infty\}$, addition is maximum, multiplication is ordinary addition extended to make $-\infty$ absorbing, the semiring zero is $-\infty$, and the semiring unit is the integer $0$. Thus $(AB)_{ij}=\max_k(A_{ik}+B_{kj})$.

## Depends on

- [Semirings and formal power series](../../semirings-and-formal-power-series.md)
- [Weighted automata over a semiring](../../weighted-automata-over-a-semiring.md)

## Proof depends on

None.

## Sources

- S. Gaubert and R. D. Katz, *Reachability problems for products of matrices in semirings*, International Journal of Algebra and Computation 16(3), 603–627 (2006), [doi:10.1142/S021819670600313X](https://doi.org/10.1142/S021819670600313X). Numbering follows [arXiv:math/0310028v1](https://arxiv.org/abs/math/0310028v1); §1 (Problems 1–3 and the discussion of mortality and the max-plus operations) and §2.1, equations (8)–(10).
