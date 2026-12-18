# Non-trivial groups in Miller's recursive family are indecomposable

Let $W_m$ be the domain of the $m$th partial recursive function $\varphi_m$, given by $\varphi_m(k)=T_m(s_1^{\,k+1})$, where $T_m$ is the $m$th Turing machine with alphabet $\{s_0,s_1\}$ and $s_1^{\,k+1}$ is the tape carrying $k+1$ successive copies of $s_1$, and for a finite presentation $P$ write $\overline{P}$ for the [group](../../../group-basics/group.md) it [presents](../../finite-generation-and-presentation/generators-and-relations/presented-group.md). Fix a recursive construction of finite presentations $\Pi_{m,n}$, for $m,n\in\mathbb{N}$, of perfect groups (groups equal to their commutator subgroup) such that $\overline{\Pi}_{m,n}=\{1\}$ if and only if $n\in W_m$, and such that every non-trivial $\overline{\Pi}_{m,n}$ has rank $2$ (the least number of elements generating it is $2$).

For every $m,n\in\mathbb{N}$, if $\overline{\Pi}_{m,n}$ is non-trivial, equivalently if $n\notin W_m$, then $\overline{\Pi}_{m,n}$ is indecomposable, that is, it is non-trivial and is not the [free product](../../../free-groups/free-products/free-product.md) of two non-trivial groups.

## Depends on

- [Group](../../../group-basics/group.md)
- [Free product of monoids and groups](../../../free-groups/free-products/free-product.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)

## Proof depends on

- [Grushko–Neumann rank formula](../../../free-groups/free-products/grushko-neumann-rank-formula.md)

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 5.3 and its proof).
