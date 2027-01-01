# Monomial factorization of Hasse–Schmidt derivations on polynomial algebras

**Theorem (Tirado Hernández, Theorem 3.16, §3.2.1, p. 13).** Let $k$ be a commutative ring, $R=k[x_1,\ldots,x_d]$ a polynomial algebra in finitely many variables, and $L=k[t_j\mid j\in J]$ a polynomial ring for an arbitrary index set $J$. Write $R_L=R\otimes_k L$ and let $M=\mathbb N^{(J)}$ be the set of finitely supported functions from $J$ to the nonnegative integers. For $\alpha\in M$, set $t^\alpha=\prod_{j\in J}t_j^{\alpha_j}$. For $n\ge 1$, let $P_n$ be the union of the subsets $qM=\{q\alpha:\alpha\in M\}$ over all prime divisors $q$ of $n$, with $P_1=\varnothing$.

Let $m\ge 1$ be finite, and let $D$ be a length-$m$ Hasse–Schmidt derivation of $R_L$ over $L$. For each $1\le n\le m$, there is a finite set $F_n\subseteq M\setminus P_n$ and, for every $\alpha\in F_n$, an infinite Hasse–Schmidt derivation $N^{n,\alpha}$ of $R$ over $k$. The derivation $D$ is the ordered composition of the factors indexed by these pairs $(n,\alpha)$, with the blocks written from $n=1$ through $n=m$ and a choice of order in each block. The factor indexed by $(n,\alpha)$ is obtained by extending $N^{n,\alpha}$ to $R_L$, substituting $\mu\mapsto t^\alpha\mu^n$, and truncating at degree $m$.

In detail, a length-$m$ Hasse–Schmidt derivation $H$ corresponds to the map $f\mapsto\sum_{i=0}^m H_i(f)\mu^i$ into $R_L[\mu]/(\mu^{m+1})$. Composition uses the corresponding endomorphisms of the truncated ring fixing $\mu$. The factor above sends $f\in R_L$ to

$$
\sum_{i=0}^{\lfloor m/n\rfloor} \widetilde N^{n,\alpha}_i(f)t^{i\alpha}\mu^{ni}\pmod{\mu^{m+1}},
$$

where $\widetilde N^{n,\alpha}_i$ is the $L$-linear extension of the $i$th component of $N^{n,\alpha}$.

## Depends on

- [Multivariate polynomials and their coefficients](../../../../Algebra/polynomials/multivariate-polynomials-and-their-coefficients/README.md) supplies the monomial notation for an arbitrary set of variables.
- [Scalar extension of Hasse–Schmidt derivations](scalar-extension-of-hasse-schmidt-derivations.md) gives the component extensions used up to the truncation length.

## Sources

- María de la Paz Tirado Hernández, [*On the behavior of modules of $m$-integrable derivations in the sense of Hasse-Schmidt under base change*](https://doi.org/10.1016/j.aim.2020.107235), *Advances in Mathematics* **370** (2020), article 107235. [arXiv:1905.01704v1](https://arxiv.org/abs/1905.01704v1): Definition 1.1, p. 2; Proposition 3.3, §3.2, p. 10; Definition 3.13 and the monomial notation preceding it, §3.2.1, p. 12; Theorem 3.16 and the opening of its proof, §3.2.1, p. 13.
