# No algorithm splits the promised triple free products in Miller's family

Let $W_m$ be the domain of the $m$th partial recursive function $\varphi_m$, given by $\varphi_m(k)=T_m(s_1^{\,k+1})$, where $T_m$ is the $m$th Turing machine with alphabet $\{s_0,s_1\}$ and $s_1^{\,k+1}$ is the tape carrying $k+1$ successive copies of $s_1$, and for a finite presentation $P$ write $\overline{P}$ for the [group](../../../group-basics/group.md) it [presents](../../finite-generation-and-presentation/generators-and-relations/presented-group.md). Fix a recursive construction of finite presentations $\Pi_{m,n}$, for $m,n\in\mathbb{N}$, of perfect groups (groups equal to their commutator subgroup) such that $\overline{\Pi}_{m,n}=\{1\}$ if and only if $n\in W_m$, and such that every non-trivial $\overline{\Pi}_{m,n}$ has rank $2$ (the least number of elements generating it is $2$).

For finite presentations $P$ and $P'$, write $P*P'$ for their free product presentation, whose generators and relators are the disjoint unions of theirs. No algorithm terminates on every input finite presentation of the form

$$
Q:=\Pi_{n,a}*\Pi_{n,b}*\Pi_{n,c},
\qquad n,a,b,c\in\mathbb{N},
\qquad |\{a,b,c\}\cap W_n|\leq1,
$$

and returns two finite presentations $P_1,P_2$ of non-trivial groups such that their [free product](../../../free-groups/free-products/free-product.md) satisfies

$$
\overline{P_1}*\overline{P_2}\cong\overline{Q}.
$$

## Depends on

- [Group](../../../group-basics/group.md)
- [Free product of monoids and groups](../../../free-groups/free-products/free-product.md)
- [Group isomorphism](../../../group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [No partial recursive function selects an element outside a recursively enumerable set](no-recursive-choice-outside-enumerable-set.md)
- [Non-trivial groups in Miller's recursive family are indecomposable](nontrivial-miller-groups-are-indecomposable.md)

## Expansion

- Prove that two finite free-product decompositions of a finitely presented group into indecomposable groups have the same number of factors and isomorphic factors after a permutation (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §5, Theorem 5.2, citing W. Magnus, A. Karrass and D. Solitar, *Combinatorial group theory*, Dover, 2004, p. 245).
- Prove that every non-trivial finitely generated group is a free product of finitely many indecomposable groups (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §5, proof of Lemma 5.4).
- Prove that there is an algorithm that, on input two finite group presentations, halts if and only if their groups are isomorphic and then outputs an explicit isomorphism on generators (used without proof in Chiodo, 2010, arXiv:1002.2786v3, §3, Lemma 3.6, p. 8, citing C. F. Miller III, *Decision problems for groups: survey and reflections*, MSRI Publ. 23, Springer, 1992).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 5.4 and its proof).
