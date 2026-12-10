# A group of order p²q² has a normal Sylow subgroup

Let $p < q$ be primes and $G$ a group of order $p^2 q^2$.

1. If $|G| \ne 36$, then $G$ has a normal Sylow $q$-subgroup.
2. If $|G| = 36$ (that is, $p = 2$ and $q = 3$), then $G$ has a normal Sylow $2$-subgroup or a normal Sylow $3$-subgroup.

## Depends on

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow subgroups
- [Normal subgroup](../../group-basics/normal-subgroup.md), for their normality

## Proof depends on

- [The number of Sylow p-subgroups divides the index of a Sylow p-subgroup](../sylow-theorems/number-of-sylow-subgroups-divides-the-index.md), for $n_q \mid p^2$
- [The number of Sylow p-subgroups is congruent to 1 modulo p](../sylow-theorems/number-of-sylow-subgroups-is-congruent-to-one.md): $n_q \in \{1, p^2\}$, and $n_q = p^2$ forces $p = q - 1$, so $p = 2$ and $q = 3$
- [A unique Sylow p-subgroup is normal](../sylow-theorems/a-unique-sylow-subgroup-is-normal.md), to turn $n_q = 1$ or $n_2 = 1$ into normality
- [A subgroup of index two is normal](../../group-basics/cosets-index-and-normality/index-two-subgroup-is-normal.md) and [A normal Sylow subgroup of a normal subgroup is normal](normal-sylow-subgroup-of-a-normal-subgroup-is-normal.md), for the case $|G| = 36$ with $n_3 = 4$ and $n_2 > 1$: then $G$ has no subgroup of order $18$
- [The kernel of the action on cosets is the normal core](../../permutation-groups/group-actions/kernel-of-action-on-cosets-is-normal-core.md), since the action on the $4$ cosets of a Sylow $3$-subgroup $Q$ has a kernel $K \le Q$ of order $3$, as $|G| > |S_4|$
- [The automorphism group of a cyclic group of order n is the unit group of Z/nZ](../../automorphisms/inner-automorphisms-and-characteristic-subgroups/automorphisms-of-a-cyclic-group.md), since conjugation gives a map $G \to \operatorname{Aut}(K)$ of order at most $2$, which must be trivial, so $K$ is central
- [Center of a group](../../group-basics/group-center.md), for $K = Z(G)$: $3$ divides $|Z(G)|$, and $|Z(G)|$ is not $12$, $18$ or $36$ because $G$ is nonabelian and a group whose quotient by its center is cyclic is abelian (a fact that has no page yet), not $9$ because $n_3 > 1$, and not $6$ because $Z(G)Q$ would then be a subgroup of order $18$
- [The product of a subgroup and a normal subgroup](../../group-basics/cosets-index-and-normality/product-with-normal-subgroup.md) and [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), for the subgroups $Z(G)Q$ and $K\langle g \rangle$ with $g$ of order $2$, and for the orders of subgroups and of their intersections
- [Sylow p-subgroups are conjugate](../sylow-theorems/sylow-subgroups-are-conjugate.md), since the central $3$-subgroup $K$ then lies in every Sylow $3$-subgroup
- [Cauchy's theorem: a finite group whose order is divisible by a prime p has an element of order p](../../permutation-groups/symmetric-groups/cauchy-theorem-groups.md), for elements of order $2$, and McKay's proof of it, which shows that the number of $g \in G$ with $g^2 = 1$ is even (a fact that has no page yet), in the final count of elements of orders $1$, $2$, $3$, $6$ and $9$ that gives the contradiction

## Remarks

The source's claims beyond the statement above. "The size 36 is a genuine exception: here $q = 3$ and $\mathbf{Z}/(3) \times A_4$ has $n_3 = 4$." (Conrad, after Theorem 5.15, p. 10.)

## Sources

- K. Conrad, *Consequences of the Sylow theorems*, expository note, PDF of 8 November 2026, <https://kconrad.math.uconn.edu/blurbs/grouptheory/sylowapp.pdf>, Theorem 5.15, p. 10, with its proof on pp. 10–11.
