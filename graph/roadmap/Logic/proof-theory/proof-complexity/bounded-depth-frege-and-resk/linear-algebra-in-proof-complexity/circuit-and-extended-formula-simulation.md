# Polynomial simulation between $\mathbb P_c$ and extended $\mathbb P_f$

For every field $\mathbb F$ and every set $V$ of variables there is a polynomial $p\in\mathbb N[t]$ such that for any [formulas](formula-proofs.md) $F,G$ over $\mathbb F$ in variables from $V$:

- Each [$\mathbb P_c(\mathbb F)$ proof](circuit-proofs.md) of $F=G$ of size $s$ yields an [extended $\mathbb P_f(\mathbb F)$ proof](extended-formula-proofs.md) of $F=G$ of size at most $p(s)$.
- Each extended $\mathbb P_f(\mathbb F)$ proof of $F=G$ of size $s$ yields a $\mathbb P_c(\mathbb F)$ proof of $F=G$ of size at most $p(s)$.

In both systems size counts the nodes on both sides of every line, summed over the proof. The same polynomial bounds both directions.

## Sources

Source: [P. Hrubeš and I. Tzameret, *Short Proofs for the Determinant Identities* (arXiv:1112.6265v2, §1.1, Proposition 2(i), p. 6) (not read; unverified)][hrubes2015short]. The bounds here are upper bounds with natural-number coefficients for each field and variable set.

[hrubes2015short]: https://arxiv.org/abs/1112.6265v2
