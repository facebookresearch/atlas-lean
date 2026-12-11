# No group of order $2^m p^n$ with $1 \le m \le 3$, $n \ge 1$ and $p$ an odd prime is simple

Let $p$ be an odd prime, and let $m$ and $n$ be integers with $1 \le m \le 3$ and $n \ge 1$. Then no group of order $2^m p^n$ is simple.

## Depends on

- [Simple group](../../group-basics/simple-group.md), for simplicity

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md)
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md)
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), for the case $n_p = 1$
- [The number of Sylow p-subgroups is the index of the normalizer of one of them](../sylow-theorems/number-of-sylow-subgroups-is-the-index-of-a-normalizer.md), [A group action is a homomorphism to the symmetric group](../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md) and [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md): for simple $G$ with $n_p > 1$, the action on the cosets of the normalizer of a Sylow $p$-subgroup embeds $G$ in $S_{n_p}$, so $|G|$ divides $n_p!$ and $n = 1$
- [Finite groups have subgroups of every prime-power order dividing their order (Sylow existence)](../sylow-existence.md), for the remaining case $p = 3$, $n_p = 4$, hence $m \ge 2$ and $|G| = 2^m \cdot 3$: the action on the $3$ cosets of a Sylow $2$-subgroup has a nontrivial normal kernel
- [A finite group with k subgroups of prime order p has k(p − 1) elements of order p](count-of-elements-of-prime-order.md)
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the divisibility arguments

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.18, p. 84.
