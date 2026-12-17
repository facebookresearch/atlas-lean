# Polynomial solution identity for a word equation

A morphism solves a constant-free word equation exactly when its word polynomials satisfy the corresponding homogeneous identity.

Let $E$ be a word equation in unknowns $\Xi=\{x_1,\dots,x_n\}$ and let $h:\Xi^*\to\Sigma^*$, where $\Sigma\subseteq\mathbb{Z}_{>0}$. Then $h$ solves $E$ if and only if

$$
S_E(L(h))\mathbin{\cdot}P(h)=\sum_{k=1}^n S_{E,x_k}(L(h))P(h(x_k))=0.
$$

Because the positive-integer polynomial encoding $P$ is injective, this identity is equivalent to equality of the two word images under $h$.

## Depends on

- [Polynomial data of a word equation](word-equation-polynomial-data.md)

## Proof depends on

None.

## Sources

- Štěpán Holub, Jan Žemlička, "Algebraic properties of word equations", *Journal of Algebra* 434 (2015), 283–301, https://doi.org/10.1016/j.jalgebra.2015.03.021; read as arXiv:1403.1951v2, https://arxiv.org/abs/1403.1951v2, Section 3, solution identity before Lemma 7
- Aleksi Saarela, "Systems of word equations, polynomials and linear algebra: A new approach", *European Journal of Combinatorics* 47 (2015), 1–14, https://doi.org/10.1016/j.ejc.2015.01.005; read as arXiv:1401.7498v1, https://arxiv.org/abs/1401.7498v1, Theorem 3.1
