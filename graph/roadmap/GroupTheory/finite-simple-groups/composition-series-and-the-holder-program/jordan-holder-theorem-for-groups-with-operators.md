# Jordan–Hölder theorem for groups with operators

Let $A$ be a group and $G$ a finite $A$-group. An *admissible composition series* of $G$ is a chain $1 = s_0 \trianglelefteq s_1 \trianglelefteq \cdots \trianglelefteq s_m = G$ of admissible subgroups, each normal in the next, such that every quotient $s_{i+1}/s_i$, an $A$-group, is nontrivial and has no normal admissible subgroups other than $1$ and itself. If $(s_i)$ and $(t_j)$ are two admissible composition series of $G$, of lengths $m$ and $n$, then $m = n$ and there is a permutation $\sigma$ of $\{0, \ldots, m - 1\}$ with $s_{i+1}/s_i \cong t_{\sigma(i)+1}/t_{\sigma(i)}$ by admissible isomorphisms.

Not part of the statement; used in the proof: every finite $A$-group has an admissible composition series, obtained as for groups by repeatedly choosing a maximal proper normal admissible subgroup; the proof uses this for the intersection of the first terms of the two series.

Not part of the statement: with $G$ acting on itself by conjugation, admissible composition series are chief series (series of normal subgroups of $G$ with no normal subgroup of $G$ strictly between consecutive terms), and their factors are isomorphic as $G$-groups (Milne, Example 6.29(a)); with $\operatorname{Aut}(G)$ acting, it is the corresponding statement for characteristic series.

## Depends on

- [Isomorphism of groups](../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md), for the isomorphisms between corresponding factors

- [Group with operators](group-with-operators.md), for $A$-groups
- [Admissible subgroup of a group with operators](admissible-subgroup.md), for admissible subgroups
- [Equivariant monoid homomorphism](admissible-homomorphism.md), for admissible isomorphisms
- [Quotient group by a normal subgroup](../../group-basics/quotient-group.md), for the factors

## Proof depends on

- [Second isomorphism theorem for groups with operators](second-isomorphism-theorem-for-groups-with-operators.md), in place of the second isomorphism theorem, in the induction of the ordinary proof
- [Every finite group has a composition series](every-finite-group-has-a-composition-series.md), whose argument, with maximal proper normal admissible subgroups, gives the admissible composition series of the intersection used in the induction
- [Correspondence theorem for groups with operators](correspondence-theorem-for-groups-with-operators.md), so that a maximal normal admissible subgroup has a quotient with no proper nontrivial normal admissible subgroups
- [Jordan–Hölder theorem](jordan-holder-theorem.md), whose proof carries over, since it uses only the isomorphism theorems

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Chapter 6, "Groups with operators", p. 97 (the Jordan–Hölder theorem continues to hold for $A$-groups), and Example 6.29, p. 98.
