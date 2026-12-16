# Sum of the exponents and the number of positive roots

Let $R^+$ be a set of positive roots for a finite-dimensional simple complex Lie algebra of rank $r$. There are $r$ exponents counted with multiplicity. If the list is $m_1,\ldots,m_r$, then

$$\sum_{i=1}^r m_i=|R^+|.$$

## Depends on

- [Simple Lie algebra](../../../../Algebra/nonassociative-algebras/simple-lie-algebra.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Exponents of a simple Lie algebra by root height](lie-exponents.md)

## Proof depends on

- [Height of a root relative to a base](root-height.md)
- [Conjugate partition](../../../../Combinatorics/integer-partitions/young-diagrams-statistics/compositions-conjugate-partitions-and-dominance/partition-conjugate.md)

## Expansion

- Define the height distribution of an ideal $I \subseteq R^+$ as $(i_1, i_2, \ldots, i_m)$ where $i_j = |\{\alpha \in I : \operatorname{ht}(\alpha) = j\}|$ and $m = \max\{\operatorname{ht}(\alpha) : \alpha \in I\}$, and define its dual partition as the multiset $\operatorname{DP}(I) = ((0)^{r - i_1}, (1)^{i_1 - i_2}, \ldots, (m - 1)^{i_{m-1} - i_m}, (m)^{i_m})$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 1, pp. 1–2).
- Prove that the positive roots of height $1$ in $R^+$ are precisely the $r$ simple roots, giving $i_1 = r$ for $I = R^+$ (not covered in Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 1, pp. 1–2).
- Prove that if $\mathcal{A}'$ is a free hyperplane arrangement with highest exponent $d$ of multiplicity $p$ and $H_1, \ldots, H_q \notin \mathcal{A}'$ are hyperplanes whose intersection $X = H_1 \cap \cdots \cap H_q$ has codimension $q$, is not contained in $\bigcup_{H \in \mathcal{A}'} H$, and satisfies $|\mathcal{A}'| - |(\mathcal{A}' \cup \{H_j\})^{H_j}| = d$ for every $1 \le j \le q$, then $\mathcal{A}' \cup \{H_1, \ldots, H_q\}$ is free with exponents $(d_1, \ldots, d_{r - q}, (d + 1)^q)$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 3, Theorem 3.1, pp. 4–6).
- Prove that for distinct positive roots $\beta_1, \ldots, \beta_q \in R^+$ of equal height $k + 1$, the intersection $X = \bigcap_{i=1}^q H_{\beta_i}$ has codimension $q$ and is not contained in $\bigcup_{\alpha \in R^+,\, \operatorname{ht}(\alpha) \le k} H_\alpha$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 4, Proposition 4.7, p. 10).
- Prove that for every ideal $I \subseteq R^+$, every integer $k \ge 1$, $I_k = \{\alpha \in I : \operatorname{ht}(\alpha) \le k\}$, and every $\beta \in I$ of height $k + 1$, $|\mathcal{A}(I_k)| - |(\mathcal{A}(I_k) \cup \{H_\beta\})^{H_\beta}| = k$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 4, Proposition 4.4, pp. 8–9, and Section 5, p. 11).
- Prove that for every ideal $I \subseteq R^+$, the ideal subarrangement $\mathcal{A}(I)$ is free with exponents $\operatorname{DP}(I)$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 1, Theorem 1.1, p. 2, and Section 5, pp. 10–11).
- Prove that the height counts of every ideal $I \subseteq R^+$ satisfy $i_1 \ge i_2 \ge \cdots \ge i_m$ (stated without proof in Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 1, footnote 3, p. 2).
- Prove that the exponents of the Weyl arrangement $\mathcal{A}(R^+)$ are given by $\operatorname{DP}(R^+)$ (Abe, Barakat, Cuntz, Hoge, and Terao, 2014, arXiv:1304.8033v4, Section 1, Corollary 1.2, p. 2).

## Sources

- T. Abe, M. Barakat, M. Cuntz, T. Hoge and H. Terao, [*The freeness of ideal subarrangements of Weyl arrangements*](https://arxiv.org/pdf/1304.8033v4), arXiv:1304.8033v4, §1, pp. 1–2, the height distribution and its rank-length dual partition; Corollary 1.2, p. 2, identifying the exponents of the Weyl arrangement $\mathcal A(R^+)$ with that partition for all positive roots.
- arXiv:1304.8033v4 (2014), read; published as T. Abe, M. Barakat, M. Cuntz, T. Hoge, and H. Terao, "The freeness of ideal subarrangements of Weyl arrangements", *Journal of the European Mathematical Society* 18 (2016), no. 6, 1339–1348.
