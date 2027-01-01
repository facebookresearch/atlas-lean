# Chain conditions on ideal vertices

Let $R$ be a commutative ring with identity. Write $\mathbb{A}(R)^*$ for the vertex set of its annihilating-ideal graph $\mathbb{AG}(R)$: the ideals $I\ne(0)$ with nonzero annihilator. Order this set by ideal inclusion.

The graph has the **ascending chain condition (ACC) on vertices** if every sequence $(I_n)_{n\ge 1}$ in $\mathbb{A}(R)^*$ with $I_n\subseteq I_{n+1}$ for all $n\ge 1$ is eventually constant: there is an integer $N\ge 1$ such that $I_n=I_N$ for all $n\ge N$.

The graph has the **descending chain condition (DCC) on vertices** if every sequence $(I_n)_{n\ge 1}$ in $\mathbb{A}(R)^*$ with $I_n\supseteq I_{n+1}$ for all $n\ge 1$ is eventually constant in the same sense.

These conditions concern inclusion, not adjacency or paths. If the vertex set is empty, both conditions hold vacuously.

## Depends on

- [The graph of ideals with nonzero annihilator](ideal-vertices.md)
- [Ideal of a ring](../../../commutative-rings/ideals-and-ideal-operations/ideal.md)

## Remarks

The source cited below is the arXiv preprint version.

## Sources

- M. Behboodi and Z. Rakeei, [*The Annihilating-Ideal Graph of Commutative Rings I*](https://arxiv.org/html/0808.3187v2) (2011), §0 for the vertex set and §1 for the ACC and DCC convention immediately before Theorem 1.1.
