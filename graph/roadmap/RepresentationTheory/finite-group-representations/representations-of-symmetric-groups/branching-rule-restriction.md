# Branching rule: restricting $V_\mu$ from $S_n$ to $S_{n-1}$

Let $n \ge 2$ and regard $S_{n-1}$ as the subgroup of $S_n$ of the permutations fixing $n$. For a [partition](young-diagrams-and-tableaux.md) $\mu$ of $n$, let $R(\mu)$ be the set of partitions $\lambda$ of $n - 1$ whose Young diagram is obtained from the Young diagram of $\mu$ by removing one square. Then the restriction of the [Specht module](specht-module.md) $V_\mu$ of $S_n$ to $S_{n-1}$ decomposes into Specht modules of $S_{n-1}$ as

$$\operatorname{Res}^{S_n}_{S_{n-1}} V_\mu \cong \bigoplus_{\lambda \in R(\mu)} V_\lambda.$$

## Depends on

- [Partitions, Young diagrams and Young tableaux](young-diagrams-and-tableaux.md)
- [Specht module $V_\lambda$](specht-module.md)

## Sources

- P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and E. Yudovina, with historical interludes by S. Gerovitch, *Introduction to Representation Theory*, Student Mathematical Library 59, American Mathematical Society, 2011; read in the authors' copy, https://math.mit.edu/~etingof/reprbook.pdf (PDF of 3 June 2024), whose numbering and printed page numbers are used: §5.16, Problem 5.16.1(a), p. 120.
- P. Etingof et al., *Introduction to Representation Theory*, arXiv:0901.0827v5, Problem 4.50(a), p. 63.
- A. Savage, [*Modern Group Theory*](https://alistairsavage.ca/mat5145/notes/MAT5145-Modern_group_theory.pdf), Fall 2017, §3.3, Corollary 3.3.10, (3.29), p. 104 (restriction); §3.2.2, Theorem 3.2.2, p. 92 (the subgroup on the first $n-1$ letters).
