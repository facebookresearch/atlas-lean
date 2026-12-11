# Tarski's alternative for group actions

A group action $G \curvearrowright X$ on a nonempty set admits a $G$-invariant finitely additive probability measure on all subsets of $X$ if and only if $X$ is not $G$-paradoxical.

**Theorem (Tarski, 1938).** Let a group $G$ act on a nonempty set $X$. Then exactly one of the following holds:

1. $X$ is $G$-paradoxical; or
2. there exists a $G$-invariant finitely additive measure $\mu : \mathcal{P}(X) \to [0, 1]$ with $\mu(X) = 1$.

**Proof outline.** (1) and (2) exclude each other, since a $G$-invariant probability measure would give

$$
1 = \mu(X) \ge \sum_i \mu(A_i) + \sum_j \mu(B_j) = \sum_i \mu(g_i A_i) + \sum_j \mu(h_j B_j) \ge 2.
$$

Conversely, if $X$ is not $G$-paradoxical, then in Tarski's equidecomposability semigroup the relation $(n+1)[X] \le n[X]$ fails for all $n \ge 1$, and Tarski's extension theorem produces an additive functional normalizing $[X] \mapsto 1$, which restricts to a $G$-invariant probability measure on $\mathcal{P}(X)$.

## Depends on

- [Paradoxical decomposition of a group action](../../amenable-groups/von-neumann-day-and-paradoxicality/paradoxical-decomposition-of-a-group-action.md)
- [Action of a monoid or a group on a set](../../../../GroupTheory/permutation-groups/group-actions/group-action.md)

## Proof depends on

- [Paradoxical decomposition of a group action](../../amenable-groups/von-neumann-day-and-paradoxicality/paradoxical-decomposition-of-a-group-action.md)

## Sources

- Alfred Tarski, *Algebraische Fassung des Maßproblems*, Fundamenta Mathematicae 31 (1938), 207–223, [DOI 10.4064/fm-31-1-207-223](https://doi.org/10.4064/fm-31-1-207-223).
- Stan Wagon, *The Banach–Tarski Paradox*, Cambridge University Press, 1993, [DOI 10.1017/CBO9780511609596](https://doi.org/10.1017/CBO9780511609596), Chapter 9, Corollary 9.2.
