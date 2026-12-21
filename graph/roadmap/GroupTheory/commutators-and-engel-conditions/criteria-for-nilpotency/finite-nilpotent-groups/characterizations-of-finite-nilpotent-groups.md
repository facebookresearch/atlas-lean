# Characterizations of finite nilpotent groups

Let $G$ be a finite group. The following are equivalent.

1. $G$ is [nilpotent](../../nilpotent-group.md).
2. Every proper subgroup $H$ of $G$ is properly contained in its [normalizer](../../../conjugacy-classes/conjugation-and-the-class-equation/normalizer.md): if $H \ne G$, then $H \subsetneq N_G(H)$.
3. Every maximal subgroup of $G$ is normal in $G$; here a maximal subgroup is a subgroup $M \ne G$ such that no subgroup $K$ satisfies $M \subsetneq K \subsetneq G$.
4. For every prime $p$, every [Sylow $p$-subgroup](../../../sylow-and-hall-subgroups/sylow-theorems/sylow-subgroup.md) of $G$ is normal in $G$.
5. There is a group isomorphism onto $G$ from the direct product of all the groups $P$, where $p$ runs over the primes dividing $|G|$ and $P$ runs over the Sylow $p$-subgroups of $G$: the group of families $(x_P)$ with one entry $x_P \in P$ for each such pair $(p, P)$, multiplied entrywise.

For the trivial group, conditions 2 and 3 hold vacuously and the product in condition 5 is empty.

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Theorem 6.18 (the Sylow direct-product criterion, via normality of the Sylow subgroups), p. 95, Lemma 6.20 (1 implies 2), p. 95, and Theorem 6.23 (equivalence of 1 and 3), p. 96.
- Keith Conrad, *Subgroup series I*, expository notes, <https://kconrad.math.uconn.edu/blurbs/grouptheory/subgpseries1.pdf> (copy read on 10 December 2026), Theorem 5.21 (nilpotency, normality of the Sylow subgroups, and the Sylow direct-product criterion), p. 20, and Theorem 5.22(1) (equivalence of 1 and 2, for nontrivial $G$), pp. 20–21.
- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842: [`Group.isNilpotent_of_finite_tfae`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/Nilpotent.lean#L1105 "Group.isNilpotent_of_finite_tfae"), for the product indexed by all pairs $(p, P)$ in condition 5.
