# Fitting's theorem: products of normal nilpotent subgroups

Let $G$ be a group and let $H$ and $K$ be normal subgroups of $G$ that are nilpotent of classes $c$ and $d$. Then $HK$ is a nilpotent normal subgroup of $G$ of class at most $c + d$.

No finiteness assumption is needed.

Proof, following Craven's proof of his Theorem 2.15. Write $\gamma_1(X) = X$ and $\gamma_{i+1}(X) = [\gamma_i(X), X]$ for the lower central series of a group $X$, so that $\gamma_{i+1}(X)$ is the term $L_i$ of [Lower central series](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/lower-central-series.md); a nilpotent group $X$ has class at most $m$ exactly when $\gamma_{m+1}(X) = 1$ ([The upper and lower central series of a nilpotent group have the same length](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/the-upper-and-lower-central-series-of-a-nilpotent-group-have-the-same-length.md)). As $H$ and $K$ are normal, $HK$ is the subgroup they generate, and commutator subgroups distribute over it when the other entry is normal: $[HK, N] = [H, N][K, N]$ and $[N, HK] = [N, H][N, K]$ for every normal subgroup $N$ of $G$ (Mathlib's `Subgroup.commutator_sup_right` and `Subgroup.commutator_sup_left`, in `Mathlib.GroupTheory.Commutator.Basic`). Applied repeatedly, this writes $\gamma_{c+d+1}(HK)$ as the product of the left-normed commutators $[M_1, M_2, \dots, M_{c+d+1}]$ with every $M_i \in \{H, K\}$, each of them a normal subgroup of $G$. If $a \ge 1$ of the $M_i$ equal $H$, such a commutator lies in $\gamma_a(H)$, and if $b \ge 1$ of them equal $K$, it lies in $\gamma_b(K)$. Among $c + d + 1$ entries, at least $c + 1$ equal $H$ or at least $d + 1$ equal $K$, so each commutator lies in $\gamma_{c+1}(H) = 1$ or in $\gamma_{d+1}(K) = 1$. Hence $\gamma_{c+d+1}(HK) = 1$.

## Depends on

- [Nilpotent group](../../commutators-and-engel-conditions/nilpotent-group.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)

## Proof depends on

- [Commutator subgroup of a group](../../commutators-and-engel-conditions/commutator-subgroup.md)
- [Lower central series](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/lower-central-series.md)
- [The upper and lower central series of a nilpotent group have the same length](../../commutators-and-engel-conditions/criteria-for-nilpotency/central-series-and-nilpotent-groups/the-upper-and-lower-central-series-of-a-nilpotent-group-have-the-same-length.md)

## Sources

- David A. Craven, *The Theory of p-Groups*, Hilary Term 2008, [author-hosted notes](https://web.mat.bham.ac.uk/D.A.Craven/docs/lectures/pgroups.pdf), Theorem 2.15 and its proof, with Corollary 2.14, p. 9, and the lower central series of Definition 2.2(iii).
