# Separators with a bounded number of products

Let $\Sigma$ be a finite alphabet and $k$ a positive integer. A binary relation on words
belongs to $k\text{-PROD}$ if it has the form

$$
S = \bigcup_{i=1}^k A_i \times B_i
$$

with $A_i,B_i \subseteq \Sigma^*$ regular languages. A factor may be empty, and the factors
need not form a partition.

For automatic relations $R,R' \subseteq \Sigma^* \times \Sigma^*$, such an $S$ is a
*$k\text{-PROD}$ separator* of $R$ from $R'$ if $R \subseteq S$ and $S \cap R' = \varnothing$.

## Depends on

- [Regular relations](regular-relations.md)

## Proof depends on

None.

## Sources

- P. Barceló, D. Figueira and R. Morvan, *Separating Automatic Relations*, MFCS 2023, full version [arXiv:2305.08727v2](https://arxiv.org/abs/2305.08727v2), §1, p. 3 (product bound), §2, p. 4 (separation), and §5, p. 10 (bounded classes).
