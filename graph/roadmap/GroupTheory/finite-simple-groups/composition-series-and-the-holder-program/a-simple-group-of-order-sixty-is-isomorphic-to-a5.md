# A simple group of order 60 is isomorphic to A₅

Let $G$ be a simple group of order $60$. Then $G$ is isomorphic to the alternating group $A_5$ of even permutations of a set with $5$ elements.

The proof follows Milne. Let $P$ be a Sylow $2$-subgroup, of order $4$, and $s_2 = [G : N_G(P)] \in \{1, 3, 5, 15\}$ the number of Sylow $2$-subgroups.

1. $s_2 = 1$ is impossible, since $P$ would be normal.
2. $s_2 = 3$ is impossible: the action of $G$ on the $3$ left cosets of $N_G(P)$ has a normal kernel, which is trivial since $G$ is simple, so $|G| = 60$ would divide $3! = 6$.
3. If $s_2 = 5$, the same action on the $5$ cosets of $N_G(P)$ embeds $G$ in $S_5$ as a subgroup of order $60$, that is of index $2$, so its image is $A_5$.
4. If $s_2 = 15$: the number $s_5$ of Sylow $5$-subgroups divides $12$ and is $\equiv 1 \pmod 5$, so $s_5 = 6$, as $s_5 = 1$ would give a normal subgroup. Distinct subgroups of prime order $5$ meet trivially, so $G$ has $6 \cdot 4 = 24$ elements of order $5$. If any two distinct Sylow $2$-subgroups met trivially, they would contain $15 \cdot 3 = 45$ further nonidentity elements, and $24 + 45 > 59$. So two Sylow $2$-subgroups $P \ne Q$ meet in a subgroup $P \cap Q$ of order $2$. Groups of order $4$ are abelian, so $P \cap Q$ is normal in $P$ and in $Q$, and its normalizer $N$ contains $P$ and $Q$. Then $4$ divides $|N|$ and $|N| > 4$, so $[G : N] \in \{1, 3, 5\}$. Index $1$ would make $P \cap Q$ normal in $G$, and index $3$ is impossible as in case 2; so $[G : N] = 5$, and the action on the $5$ cosets of $N$ would identify $G$ with $A_5$ as in case 3, which is impossible because $A_5$ has $5$ Sylow $2$-subgroups; so case 4 does not occur.

## Expansion

Statement prerequisites:

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphism with $A_5$

- [Simple group](../../group-basics/simple-group.md), for simple groups
- [Alternating group on a finite set](../../permutation-groups/symmetric-groups/alternating-group.md), for $A_5$

Proof prerequisites:

- [The number of Sylow p-subgroups is congruent to 1 modulo p](../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md), for $s_2 \equiv 1 \pmod 2$ and $s_5 \equiv 1 \pmod 5$
- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $s_2 \mid 15$ and $s_5 \mid 12$
- [The number of Sylow p-subgroups is the index of the normalizer of one of them](../../sylow-and-hall-subgroups/sylow-theorems/number-of-sylow-subgroups-is-the-index-of-a-normalizer.md), for $s_2 = [G : N_G(P)]$
- [A unique Sylow p-subgroup is normal](../../sylow-and-hall-subgroups/sylow-theorems/a-unique-sylow-subgroup-is-normal.md), to exclude $s_2 = 1$ and $s_5 = 1$
- [A group action is a homomorphism to the symmetric group](../../permutation-groups/group-actions/action-as-homomorphism-to-symmetric-group.md), to turn the action on left cosets into a homomorphism to a symmetric group
- [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md), since the kernel of the action on the cosets of a subgroup is its normal core, a normal subgroup, trivial for simple $G$
- [The alternating group is the only subgroup of index two of the symmetric group](the-alternating-group-is-the-only-subgroup-of-index-two.md), to identify an index-two subgroup of $S_5$ with $A_5$ in cases 3 and 4
- [A group of order p² is abelian for a prime p](../../finite-p-groups/basic-structure-of-finite-p-groups/a-group-of-order-p-squared-is-abelian.md), since Sylow $2$-subgroups of order $4$ are abelian, in case 4
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the divisibility and counting arguments

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.19, pp. 84–85.
