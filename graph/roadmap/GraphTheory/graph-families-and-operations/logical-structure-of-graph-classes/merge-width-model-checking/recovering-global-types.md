# Recovering all vertex types in a fixed signature

Fix $k\geq 1$, $q\in\mathbb N$ and a finite signature $\sigma$ of unary and binary relations. Given a $\sigma$-structure $A$ and the named local $(k,q)$-type of every vertex, one can compute the full $(k,q)$-types of **all** vertices together in time $O_{k,q,\sigma}(|V(A)|+|E(A)|)$, where $E(A)$ is the Gaifman edge set.

## Depends on

- [Distance rank and local types](distance-rank-and-types.md)

## Proof depends on

- [Rank-preserving locality](rank-preserving-locality.md)
- [A finite set of local type codes](bounded-local-types.md)

## Sources

- J. Dreier and S. Toruńczyk, “Merge-Width and First-Order Model Checking,” [STOC 2025](https://doi.org/10.1145/3717823.3718259); [arXiv:2502.18065v1](https://arxiv.org/abs/2502.18065v1), Lemma 4.2 and its proof in Section 4.2, Observations 4.3 and 4.5–4.8.
