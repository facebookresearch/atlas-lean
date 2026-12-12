# Every slice is semilinear

Every slice $S \subseteq \mathbb N^k$ is semilinear: there are $n \ge 0$, vectors $\mathbf b_1, \dots, \mathbf b_n \in \mathbb N^k$ and finite sets $P_1, \dots, P_n \subseteq \mathbb N^k$ with $S = \bigcup_{i \le n} (\mathbf b_i + \langle P_i \rangle)$, where $\mathbf b + \langle P \rangle = \{\mathbf b + \lambda_1 \mathbf p_1 + \dots + \lambda_r \mathbf p_r \mid \lambda_1, \dots, \lambda_r \in \mathbb N\}$ for $P = \{\mathbf p_1, \dots, \mathbf p_r\}$. Consequently every ascending chain $S_1 \subseteq S_2 \subseteq \cdots$ of slices in $\mathbb N^k$ is stationary: there is $m$ with $S_m = \bigcup_{i \ge 1} S_i$.

## Depends on

- [Slices and slice closures of sets of vectors](slices-and-slice-closures.md)
- [Semilinear set of vectors](../../context-free-languages/closure-and-pumping/parikh-images-and-semilinear-sets/is-semilinear.md)

## Proof depends on

None.

## Expansion

The statement is Theorem 7 and Proposition 8 of Ciobanu and Zetzsche, who attribute Theorem 7 to Eilenberg and Schützenberger (Proposition 7.3 of their paper) and Proposition 8 to their Corollary 12.3. Ganardi, Majumdar, Pavlogiannis, Schütze and Zetzsche prove the first sentence as their Theorem 3.1 ("Every slice is semilinear"), by Lemmas 3.2 and 3.3 from Dickson's lemma, and give the same two locators for Eilenberg and Schützenberger. Ciobanu and Zetzsche derive the chain condition from the first sentence: the union $S$ of the chain is a slice, hence semilinear, so it is built by slice operations from a finite set $F$ of base vectors and base-plus-period vectors; $F$ lies in some $S_m$, which is a slice, so $S \subseteq S_m$. A good expansion gives Dickson's lemma, the two lemmas of the proof and the chain condition a page each.

## Sources

- Samuel Eilenberg and Marcel-Paul Schützenberger, "Rational sets in commutative monoids", *Journal of Algebra* 13 (1969), 173–191, <https://doi.org/10.1016/0021-8693(69)90070-2>: Proposition 7.3 and Corollary 12.3, as cited by the next source.
- Laura Ciobanu and Georg Zetzsche, "Slice closures of indexed languages and word equations with counting constraints", 39th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2024), 2024, <https://doi.org/10.1145/3661814.3662134>; read as the authors' preprint arXiv:2405.07911v1, Section 2: Theorem 7 ("Every slice is semilinear.") and Proposition 8 and its proof.
- Moses Ganardi, Rupak Majumdar, Andreas Pavlogiannis, Lia Schütze and Georg Zetzsche, "Reachability in bidirected pushdown VASS", 49th International Colloquium on Automata, Languages, and Programming (ICALP 2022), LIPIcs 229, Article 124, 124:1–124:20, <https://doi.org/10.4230/LIPIcs.ICALP.2022.124>, Section 3: Theorem 3.1 with Lemmas 3.2 and 3.3.
