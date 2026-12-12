# Every slice is semilinear

Every slice $S \subseteq \mathbb N^k$ is semilinear: there are $n \ge 0$, vectors $\mathbf b_1, \dots, \mathbf b_n \in \mathbb N^k$ and finite sets $P_1, \dots, P_n \subseteq \mathbb N^k$ with $S = \bigcup_{i \le n} (\mathbf b_i + \langle P_i \rangle)$, where $\mathbf b + \langle P \rangle = \{\mathbf b + \lambda_1 \mathbf p_1 + \dots + \lambda_r \mathbf p_r \mid \lambda_1, \dots, \lambda_r \in \mathbb N\}$ for $P = \{\mathbf p_1, \dots, \mathbf p_r\}$. Consequently every ascending chain $S_1 \subseteq S_2 \subseteq \cdots$ of slices in $\mathbb N^k$ is stationary: there is $m$ with $S_m = \bigcup_{i \ge 1} S_i$.

The statement is not effective: whether a semilinear representation of a given slice can be computed depends on how the slice is presented.

## Depends on

- [Slices and slice closures of sets of vectors](slices-and-slice-closures.md)
- [Semilinear set of vectors](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. The second sentence is the ascending chain condition of Eilenberg and Schützenberger (their Corollary 12.3); the source derives it from the first as follows: the union $S$ of the chain is a slice, hence semilinear, so it is built by slice operations from a finite set $F$ of base vectors and base-plus-period vectors, and $F$ lies in some $S_m$, which is a slice. The source notes that the set of reachable configurations of a lossy counter system is always a slice, being downward closed, but cannot be computed for a given lossy counter system (Mayr, *Theoretical Computer Science* 297 (2003), Remark 14), to show that effectiveness depends on the presentation.

## Sources

- Samuel Eilenberg and Marcel-Paul Schützenberger, "Rational sets in commutative monoids", *Journal of Algebra* 13 (1969), 173–191, <https://doi.org/10.1016/0021-8693(69)90070-2>: Proposition 7.3 (every slice is semilinear) and Corollary 12.3 (ascending chains of slices are stationary), as cited by the next source.
- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 2: Theorem 7 (Eilenberg and Schützenberger), Proposition 8 and its proof. The source also cites an alternative proof of Theorem 7 in Ganardi, Majumdar, Pavlogiannis, Schütze and Zetzsche, "Reachability in bidirected pushdown VASS" (ICALP 2022); that paper was not read.
