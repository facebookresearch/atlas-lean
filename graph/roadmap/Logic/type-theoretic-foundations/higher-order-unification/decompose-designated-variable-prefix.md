# Decomposing successive applications of designated variables

Let $M$ be a lambda term, and let $x_1,\ldots,x_m$ be a finite list of pairwise distinct variables, with $m\ge 0$. There are a finite sequence of indices $i_1,\ldots,i_k$ in $\{1,\ldots,m\}$ and a term $R$ such that

$$
M=x_{i_1}(\cdots(x_{i_k}\,R)\cdots),
$$

and $R$ is not syntactically an application $x_j\,N$ for any $1\le j\le m$ and any term $N$. The equality is syntactic, without $\beta$-reduction. Indices may repeat, and the sequence may be empty, in which case $M=R$.

## Depends on

- [Higher-order unification and its order](higher-order-unification-and-its-order.md)

## Proof depends on

None.

## Sources

- S. Spies and Y. Forster, "Undecidability of higher-order unification formalised in Coq", Proceedings of the 9th ACM SIGPLAN International Conference on Certified Programs and Proofs (CPP 2020), ACM, 2020, doi:10.1145/3372885.3373832, Section 4, Lemma 4.5.
