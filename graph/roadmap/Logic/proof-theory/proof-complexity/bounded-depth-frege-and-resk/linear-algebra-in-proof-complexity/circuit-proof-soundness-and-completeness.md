# Soundness and completeness of $\mathbb P_c$

Let $\mathbb F$ be a field, $V$ any set of variables, and $F,G$ [arithmetic circuits](circuit-proofs.md) over $\mathbb F$ in these variables. Write $\widehat F,\widehat G\in\mathbb F[V]$ for their formal polynomials, evaluating variable leaves as indeterminates, field elements as constants and each gate by its indicated operation. Then

$$
\text{there is a }\mathbb P_c(\mathbb F)\text{ proof ending in }F=G
\quad\Longleftrightarrow\quad \widehat F=\widehat G.
$$

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, Proposition 1) (not read; unverified)][hrubes2015short].

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
