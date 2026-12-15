# Non-trivial groups in Miller's recursive family are indecomposable

Let $W_m$ be the domain of the $m$th partial recursive function, and for a finite presentation $P$ write $\overline{P}$ for the [group](../../../group-basics/group.md) it [presents](../../finite-generation-and-presentation/generators-and-relations/presented-group.md). Fix a recursive construction of finite presentations $\Pi_{m,n}$, for $m,n\in\mathbb{N}$, of perfect groups such that $\overline{\Pi}_{m,n}=\{1\}$ if and only if $n\in W_m$, and such that every non-trivial $\overline{\Pi}_{m,n}$ has [rank](../../../finite-p-groups/coclass-and-rank-of-p-groups/min-generators.md) $2$.

For every $m,n\in\mathbb{N}$, if $\overline{\Pi}_{m,n}$ is non-trivial, equivalently if $n\notin W_m$, then $\overline{\Pi}_{m,n}$ is indecomposable as a [free product](../../../free-groups/free-products/free-product.md).

## Depends on

- [Group](../../../group-basics/group.md)
- [Free product of monoids and groups](../../../free-groups/free-products/free-product.md)
- [Group given by generators and relations](../../finite-generation-and-presentation/generators-and-relations/presented-group.md)
- [Minimal number of generators of a subgroup](../../../finite-p-groups/coclass-and-rank-of-p-groups/min-generators.md)

## Proof depends on

- [Grushko–Neumann rank formula](../../../free-groups/free-products/grushko-neumann-rank-formula.md)

## Expansion

- Define the enumeration of partial recursive functions and their domains $W_m$ by Turing machines (Chiodo, arXiv:1002.2786v3, §2).
- Define free-product indecomposability (Chiodo, arXiv:1002.2786v3, §1).
- Define perfect groups (Chiodo, arXiv:1002.2786v3, §2).

## Sources

- M. Chiodo, "Finding non-trivial elements and splittings in groups", Journal of Algebra 331 (2011), no. 1, 271–284, https://doi.org/10.1016/j.jalgebra.2010.12.013; arXiv:1002.2786v3 (Lemma 5.3 and its proof).
