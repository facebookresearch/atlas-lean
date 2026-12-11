# Updating types when the Gaifman graph grows

A **Gaifman-increasing modification** of a binary structure $A$ names new unary or binary relations by quantifier-free formulas and then forgets relation symbols, giving a structure $B$ on the same domain. Every Gaifman edge of $A$ must still be an edge of $B$. The order $h$ of the modification is the total length of the defining formulas plus the number of symbols forgotten.

Fix $k\geq 1$ and $q,w,h\in\mathbb N$, and put $s=\rho(k,q)$. Suppose that in **both** $A$ and $B$ every vertex reaches at most $w$ unary predicates within distance $2s$. Given $A$, the modification of order $h$ specifying $B$, and all vertex local $(k,q)$-types in $A$, one can compute every vertex local $(k,q)$-type in $B$ in time $O_{k,q,w,h,\sigma_2}(|V(B)|+|E(B)|)$. Here $\sigma_2$ is the binary vocabulary of $A$ and $E(B)$ is the new Gaifman edge set. The constant does not depend on the total number of part names.

## Depends on

- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

- [A finite set of local type codes](bounded-local-types.md)
- [Recovering all vertex types in a fixed signature](recovering-global-types.md)

## Expansion

Separate Gaifman-preserving changes (Lemma 4.21) from adding a relation defined by $\alpha(x)\land\beta(y)$ (Lemma 4.22). In the latter case the doubled radius bounds the relevant unary vocabulary near the new edges. The proof needs the rank-preserving rewrites for both kinds of distance atom in that reduct, followed by the reduction of a general quantifier-free modification to these cases.

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Section 4.7, Definitions 4.17–4.18, Proposition 4.19, Remark 4.20 and Lemmas 4.21–4.22.
